import Uniform2752JoinFrameKeys
import Uniform2752JoinTip

/-! At each row boundary the installer doubles the origin. The
level is needed only for internal producers, before the subtraction
in the last row can wrap around. -/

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

theorem layer_count (l : Layer) : count l = 2*leaves (layer l) := by cases l <;> decide

private theorem log_step (lo : 1 ≤ j) :
    Nat.log2 (j+1) = if j+1 = 2^(Nat.log2 j+1) then Nat.log2 j+1 else Nat.log2 j := by
  have low := Nat.log2_self_le (by omega : j ≠ 0)
  have high : j < 2^(Nat.log2 j+1) := (Nat.log2_lt (by omega : j ≠ 0)).mp (by omega)
  have mono : Nat.log2 j ≤ Nat.log2 (j+1) := by
    by_contra! h
    have := (Nat.log2_lt (by omega : j+1 ≠ 0)).mp h
    omega
  split
  next eq =>
    have strict : Nat.log2 j+1 ≤ Nat.log2 (j+1) := by
      by_contra! h
      have := (Nat.log2_lt (by omega : j+1 ≠ 0)).mp h
      omega
    have top : Nat.log2 (j+1) < Nat.log2 j+1+1 := by
      apply (Nat.log2_lt (by omega : j+1 ≠ 0)).mpr
      rw [Nat.pow_succ _ (Nat.log2 j+1)]
      omega
    omega
  next ne =>
    have := (Nat.log2_lt (by omega : j+1 ≠ 0)).mpr
      (by omega : j+1 < 2^(Nat.log2 j+1))
    omega

theorem position_nat (lo : 1 ≤ j) (hi : j < count l) :
    (LowerFrames.position l j).1.toNat = 2^Nat.log2 j ∧
    (j < leaves (layer l) → (LowerFrames.position l j).2.toNat = level (layer l) j) := by
  have bound := count_le l
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases zero : j = 0
    · subst j;cases l <;> exact ⟨rfl,fun _ => rfl⟩
    obtain ⟨start,prev⟩ := ih (by omega) (by omega)
    have low := Nat.log2_self_le zero
    have twice : ((LowerFrames.position l j).1 <<< (1 : Nat)).toNat = 2^(Nat.log2 j+1) := by
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,start,Nat.pow_succ]
      omega
    have test : w (j+1) = (LowerFrames.position l j).1 <<< (1 : Nat) ↔
        j+1 = 2^(Nat.log2 j+1) := by
      rw [← BitVec.toNat_inj,twice,small (by omega)]
    simp only [LowerFrames.position,test]
    split
    next eq =>
      refine ⟨?_,fun innerPos => ?_⟩
      · rw [twice,log_step (by omega),if_pos eq]
      · have depthLt := (inner (by omega) innerPos).2.2
        rw [BitVec.toNat_add,prev (by omega),show (-1#64).toNat = 2^64-1 from rfl,level,level]
        rw [log_step (by omega),if_pos eq] at depthLt ⊢
        have := sizes (layer l)
        omega
    next ne =>
      refine ⟨?_,fun innerPos => ?_⟩
      · rw [start,log_step (by omega),if_neg ne]
      · rw [prev (by omega),level,level,log_step (by omega),if_neg ne]

#print axioms position_nat
end
end Alias29.U2752.JoinSweep
