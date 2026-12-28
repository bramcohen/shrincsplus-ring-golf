import Uniform2752JoinFrameReads

/-! Decode the installed child and parent indices and the modulus
read through the parent. The two leaf depths share the same rule. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}

theorem left_read (h : Fields l j s) (hi : j < count l) :
    read s (base j+16) = if j < count l/2 then base (2*j) else 0 := by
  have := count_le l
  rw [read_at,show w 16 = 16 from rfl,h.left]
  split
  · rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,
      BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,small (by omega),
      show (0x92000 : Word).toNat = 0x92000 from rfl]
    unfold base
    omega
  · rfl

theorem parent_read (h : Fields l j s) (hi : j < count l) :
    read s (base j+20) = base (j/2) := by
  have := count_le l
  rw [read_at,show w 20 = 20 from rfl,h.parent,BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,small (by omega),
    show (0x92000 : Word).toNat = 0x92000 from rfl]
  unfold base
  omega

theorem label_read (h : Fields l j s) : read s (base j+12) = modulus l j := by
  have fit : modulus l j ≤ 512 := by
    cases l <;> simp only [modulus,LowerFrames.schedule] <;> split_ifs <;> decide
  rw [read_at,show w 12 = 12 from rfl,h.modulus,BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,small (by omega),Nat.mod_eq_of_lt (by omega)]

theorem header_read (h : Fields l j s) :
    s.getMem (w (base j+32)) =
      LowerFrames.header l j (LowerFrames.origin l j) (LowerFrames.level l j) := by
  rw [← show addr j+32 = w (base j+32) from bv_ofNat_add _ _]
  exact h.header

#print axioms left_read
#print axioms parent_read
#print axioms label_read
#print axioms header_read
end
end Alias29.U2752.JoinSweep
