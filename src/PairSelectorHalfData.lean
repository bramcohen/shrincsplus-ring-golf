import PairSelectorTable
import InputLayout2752
import Alias29StartBase

/-! §3.4. Use the same two banks as the byte selector, with a little-endian
absolute pair header address in each entry. An even offset in the verifier
data is enough for every LHU, including the final halfword of each bank. -/

namespace Alias29.U2752.PairSelector.Half
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (layer)
set_option autoImplicit false

def pointer (j : Nat) : BitVec 16 := BitVec.ofNat 16 (0x3608 + 8 * entry j)

def data : List Byte :=
  (List.range 1160).map fun k => (pointer (k / 2)).extractLsb' (8 * (k % 2)) 8

theorem size : data.length = 1160 := by simp [data]

theorem read (j k : Nat) (hj : j < 580) (hk : k < 2) :
    data[2*j+k]'(by rw [size]; omega) = (pointer j).extractLsb' (8*k) 8 := by
  simp only [data, List.getElem_map, List.getElem_range]
  rw [show (2*j+k)/2 = j by omega, show (2*j+k)%2 = k by omega]

attribute [local irreducible] data

/-- An aligned pair of consecutive bytes occupies one machine word. -/
theorem halfword (s : MachineState) (a : Nat) (even : a % 2 = 0) (fits : a+1 < 2^64) :
    s.getHalfword (BitVec.ofNat 64 a) =
      s.getByte (BitVec.ofNat 64 (a+1)) ++ s.getByte (BitVec.ofNat 64 a) := by
  have lo := bv_ofNat_toNat_of_lt (show a < 2^64 by omega)
  have hi := bv_ofNat_toNat_of_lt fits
  have same : alignToDword (BitVec.ofNat 64 (a+1)) = alignToDword (BitVec.ofNat 64 a) := by
    rw [← BitVec.toNat_inj, alignToDword_toNat, alignToDword_toNat, hi, lo]
    omega
  simp only [MachineState.getHalfword, MachineState.getByte, same, byteOffset_eq, hi, lo]
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [BitVec.getLsbD_append]
  simp only [extractByte, extractHalfword, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, h, decide_true, Bool.true_and]
  split
  · rename_i small
    rw [decide_eq_true small, Bool.true_and, show a%8/2*16+i = a%8*8+i by omega]
  · rw [decide_eq_true (show i-8 < 8 by omega), Bool.true_and,
      show a%8/2*16+i = (a+1)%8*8+(i-8) by omega]

structure Present (s : MachineState) (base : Nat) : Prop where
  above : 0x38d0 ≤ base
  fits : base + 1160 ≤ MEMORY_BYTES
  even : base % 2 = 0
  word : ∀ j < 580, s.getHalfword (BitVec.ofNat 64 (base + 2*j)) = pointer j

theorem initial (kg sg vf : Image) (input : Input Alias29.U2752.size .verify)
    (limit : vf.byteSize < MAX_PROGRAM_BYTES) (before after : List Byte)
    (placed : vf.data = before ++ data ++ after) (align : before.length % 2 = 0) :
    Present (initialState (submission kg sg vf) .verify input) (dataBase vf + before.length) := by
  have fit := dataBase_add_length_le vf limit
  have len : vf.data.length = before.length + 1160 + after.length := by
    rw [placed, List.length_append, List.length_append, size]
  have even : (dataBase vf + before.length) % 2 = 0 := by
    have := dataBase_aligned vf
    omega
  refine ⟨?_, by omega, even, ?_⟩
  · unfold dataBase MEMORY_BYTES
    unfold Image.byteSize MAX_PROGRAM_BYTES at limit
    omega
  · intro j hj
    have byte (k : Nat) (hk : k < 2) :
        (initialState (submission kg sg vf) .verify input).getByte
          (BitVec.ofNat 64 (dataBase vf + before.length + 2*j + k)) =
            (pointer j).extractLsb' (8*k) 8 := by
      have index : before.length + (2*j+k) < vf.data.length := by omega
      have get : (initialState (submission kg sg vf) .verify input).getByte
          (BitVec.ofNat 64 (dataBase vf + (before.length + (2*j+k)))) =
            vf.data[before.length + (2*j+k)] :=
        (loaded (kg:=kg) (sg:=sg) (vf:=vf) .verify input limit).data _ index
      rw [Nat.add_assoc, Nat.add_assoc, get]
      simp only [placed, List.getElem_append_left (by rw [List.length_append, size]; omega :
        before.length + (2*j+k) < (before ++ data).length),
        List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact read j k hj hk
    rw [halfword _ _ (by omega) (by unfold MEMORY_BYTES at fit; omega), byte 1 (by decide)]
    have low := byte 0 (by decide)
    rw [Nat.add_zero] at low
    rw [low]
    exact BitVec.extractLsb'_append_extractLsb' (w := 8) (len := 8)

variable {s t : MachineState} {base : Nat}

theorem Present.keep (h : Present s base)
    (same : ∀ a : Word, 0x38d0 ≤ a.toNat → base < a.toNat + 8 → a.toNat < base + 1160 →
      t.getMem a = s.getMem a) :
    Present t base := by
  refine ⟨h.above, h.fits, h.even, ?_⟩
  intro j hj
  have exactAddr : (BitVec.ofNat 64 (base + 2*j)).toNat = base + 2*j := by
    have := h.fits
    unfold MEMORY_BYTES at this
    exact bv_ofNat_toNat_of_lt (by omega)
  have low := h.above
  rw [← h.word j hj]
  unfold MachineState.getHalfword
  rw [same]
  all_goals rw [alignToDword_toNat, exactAddr]; omega

def rowAddress (base : Nat) (l : Fin 4) (i : Fin 9) : Word :=
  BitVec.ofNat 64 (base + 2 * row l i)

/-- Read the header address without truncation. Each old byte encodes
nine times the slot, so the new absolute pointers have stride 72. -/
theorem Present.address (h : Present s base) (l : Fin 4) (i : Fin 9) {n : Nat}
    (ok : n < (layer l.val).width - 1) :
    let a := rowAddress base l i + BitVec.ofNat 64 (2*n)
    accessValid a 2 = true ∧ (s.getHalfword a).zeroExtend 64 =
      BitVec.ofNat 64 (0x3600 + 72 * (layer l.val).schedule i n + 8) := by
  obtain ⟨bound, eq, small⟩ := lookup l i n ok
  dsimp only [rowAddress]
  rw [bv_ofNat_add, Nat.add_assoc, ← Nat.mul_add]
  constructor
  · have fit := h.fits
    have even := h.even
    unfold MEMORY_BYTES at fit
    apply accessValid_of_nat
    · unfold MEMORY_BYTES
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
  · rw [h.word _ bound, pointer]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 0x3608 + 8 * entry (row l i + n) < 2^16 by omega)]
    congr 1
    omega

#print axioms size
#print axioms read
#print axioms halfword
#print axioms initial
#print axioms Present.keep
#print axioms Present.address
end Alias29.U2752.PairSelector.Half
