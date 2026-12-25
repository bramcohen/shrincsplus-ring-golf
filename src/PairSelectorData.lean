import PairSelectorTable
import InputLayout2752
import Alias29StartBase

/-! §3.4. The selector table may be embedded anywhere in the data
section. The fixed pair area ends just below 0x38d0. The caller must
preserve the table from loading until it enters the chain loop. -/

namespace Alias29.U2752.PairSelector
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (layer)
set_option autoImplicit false
attribute [local irreducible] data

structure Present (s : MachineState) (base : Nat) : Prop where
  above : 0x38d0 ≤ base
  fits : base + 580 ≤ MEMORY_BYTES
  byte : ∀ j < 580, s.getByte (BitVec.ofNat 64 (base + j)) = BitVec.ofNat 8 (entry j)

theorem initial (kg sg vf : Image) (input : Input Alias29.U2752.size .verify)
    (limit : vf.byteSize < MAX_PROGRAM_BYTES) (before after : List Byte)
    (placed : vf.data = before ++ data ++ after) :
    Present (initialState (submission kg sg vf) .verify input) (dataBase vf + before.length) := by
  have fit := dataBase_add_length_le vf limit
  have len : vf.data.length = before.length + 580 + after.length := by
    rw [placed, List.length_append, List.length_append, size]
  constructor
  · unfold dataBase MEMORY_BYTES
    unfold Image.byteSize MAX_PROGRAM_BYTES at limit
    omega
  · omega
  · intro j hj
    have index : before.length + j < vf.data.length := by omega
    have get : (initialState (submission kg sg vf) .verify input).getByte
        (BitVec.ofNat 64 (dataBase vf + (before.length + j))) = vf.data[before.length+j] :=
      (loaded (kg:=kg) (sg:=sg) (vf:=vf) .verify input limit).data _ index
    rw [Nat.add_assoc, get]
    simp only [placed, List.getElem_append_left (by rw [List.length_append, size]; omega :
      before.length + j < (before ++ data).length),
      List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact read j hj

variable {s t : MachineState} {base : Nat}

/-- Keeping only the aligned words touched by the 580 bytes suffices.
The previous HASH output and every word of the ten slots lie below
these words. -/
theorem Present.keep (h : Present s base)
    (same : ∀ a : Word, 0x38d0 ≤ a.toNat → base < a.toNat + 8 → a.toNat < base + 580 →
      t.getMem a = s.getMem a) :
    Present t base := by
  refine ⟨h.above, h.fits, ?_⟩
  intro j hj
  have exactAddr : (BitVec.ofNat 64 (base + j)).toNat = base + j := by
    have := h.fits
    unfold MEMORY_BYTES at this
    exact bv_ofNat_toNat_of_lt (by omega)
  have low := h.above
  rw [← h.byte j hj]
  unfold MachineState.getByte
  rw [same]
  all_goals rw [alignToDword_toNat, exactAddr]; omega

theorem Present.address (h : Present s base) (l : Fin 4) (i : Fin 9) {n : Nat}
    (ok : n < (layer l.val).width - 1) :
    let a := BitVec.ofNat 64 (base + (row l i + n))
    accessValid a 1 = true ∧
      ((s.getByte a).zeroExtend 64 <<< 3) + 0x3608#64 =
        BitVec.ofNat 64 (0x3600 + 72 * (layer l.val).schedule i n + 8) := by
  obtain ⟨bound, eq, small⟩ := lookup l i n ok
  have fit := h.fits
  dsimp only
  constructor
  · apply accessValid_of_nat
    · unfold MEMORY_BYTES at *
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    · exact Nat.mod_one _
  · rw [h.byte _ bound]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show entry (row l i + n) < 2^8 from small),
      Nat.mod_eq_of_lt (show entry (row l i + n) < 2^64 by omega), eq]
    omega

#print axioms initial
#print axioms Present.keep
#print axioms Present.address
end Alias29.U2752.PairSelector
