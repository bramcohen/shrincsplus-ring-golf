import Uniform2752JoinPosition

/-! The shallow HT1 tips occupy indices 960 through 991. The
remaining indices start again at zero at heap position 1024. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s : MachineState} {j : Nat}

theorem leaf_number (lo : count l/2 ≤ j) (hi : j < count l) :
    (LowerFrames.leaf l j (LowerFrames.origin l j)).toNat = leaf (layer l) j := by
  have bound := count_le l
  have size := sizes (layer l)
  have eq := layer_count l
  have cut : LowerFrames.cut l = 2^depth (layer l) := by cases l <;> decide
  rw [LowerFrames.leaf,cut,leaf]
  by_cases short : j < 2^depth (layer l)
  · rw [if_pos short,if_neg (by omega),BitVec.toNat_add,small (by omega)]
    cases l <;> simp only [layer,leaves,depth,LowerFrames.bias,LowerFrames.choose] at short lo ⊢
    · change j < 512 at short
      change 1024/2 ≤ j at lo
      omega
    · rw [show (-32#64).toNat = 18446744073709551584 by decide]
      change _ = j + 992 - 1024
      change 1984/2 ≤ j at lo
      omega
    · change j < 512 at short
      change 1024/2 ≤ j at lo
      omega
  · rw [if_neg short,if_pos (by omega),BitVec.toNat_sub,small (by omega),LowerFrames.origin,
      (position_nat (by omega) hi).1]
    have upper : Nat.log2 j < depth (layer l)+1 := by
      apply (Nat.log2_lt (by omega : j ≠ 0)).mpr
      rw [Nat.pow_succ];omega
    have same : Nat.log2 j = depth (layer l) := by
      by_contra! ne
      exact short ((Nat.log2_lt (by omega : j ≠ 0)).mp (by omega))
    rw [same]
    omega

theorem tip_pointer (h : Fields l j s) (lo : count l/2 ≤ j) (hi : j < count l) :
    read s (base j+40) = 0x80000 + 72*leaf (layer l) j := by
  have eq := layer_count l
  have lt := leaf_lt (t := layer l) (j := j) (by omega) (by omega)
  rw [read_at,show w 40 = 40 from rfl,h.triple lo,BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_mul,leaf_number lo hi,
    show (72 : Word).toNat = 72 from rfl,show (0x80000 : Word).toNat = 0x80000 from rfl]
  omega

#print axioms leaf_number
#print axioms tip_pointer
end
end Alias29.U2752.JoinSweep
