import SignLogHeapFrames2752

/-! See docs/reduction/SignLogInstaller2752.md. -/
namespace Alias29.U2752.LogHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.PathWindow (slice slice_at slice_run Quiet)
open LowerFrames (choose w count count_le)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {l : Layer} {j : Nat}

private def maxCap (j : Nat) : Nat :=
  if j < 4 then 11800 else if j < 8 then 2540 else if j < 32 then 1250 else if j < 128 then 350
  else if j < 512 then 105 else 9

/-- A piecewise linear bound on the cumulative number of slots up
to (but excluding) j. Each slope bounds every layer over that range. -/
private def budget (j : Nat) : Nat :=
  if j < 4 then 11800*j else if j < 8 then 47200 + 2540*(j-4)
  else if j < 32 then 57360 + 1250*(j-8)
  else if j < 128 then 87360 + 350*(j-32)
  else if j < 512 then 120960 + 105*(j-128)
  else 161280 + 9*(j-512)

private theorem cap_le (l : Layer) (j : Nat) : capacity l j ≤ maxCap j := by
  cases l <;> simp only [capacity,schedule,maxCap] <;> split_ifs <;> first | decide | omega

theorem cap_pos (lo : 2 ≤ j) (hi : j < count l) : 0 < capacity l j := by
  cases l <;> simp only [capacity,schedule,count,choose] at hi ⊢ <;>
    split_ifs <;> first | decide | omega

private theorem increment (l : Layer) (j : Nat) :
    budget j + capacity l j ≤ budget (j+1) := by
  apply Nat.le_trans (Nat.add_le_add_left (cap_le l j) _)
  unfold budget maxCap
  split_ifs <;> omega

private theorem budget_le (h : j ≤ count l) : 0xc0000 + 72 * budget j ≤ 0xfcf000 := by
  have := count_le l
  unfold budget
  split_ifs <;> omega

private theorem advance_nat (h : j < count l)
    (ih : (lists l j).toNat ≤ 0xc0000 + 72 * budget j) :
    (lists l (j+1)).toNat = (lists l j).toNat + 72 * capacity l j := by
  have inc := increment l j
  have := budget_le (show j+1 ≤ count l from h)
  rw [lists,advance,stop,output,limit]
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,w,BitVec.toNat_ofNat]
  omega

private theorem list_budget (h : j ≤ count l) :
    (lists l j).toNat ≤ 0xc0000 + 72 * budget j := by
  induction j with
  | zero => change (0xc0000 : Word).toNat ≤ _; decide
  | succ j ih =>
    have b := ih (by omega)
    have inc := increment l j
    rw [advance_nat h b]
    omega

/-- The first run, second run and ordered pointer buffers advance by
exactly 72 bytes per capacity unit, without wraparound. -/
theorem list_step (h : j < count l) :
    (lists l (j+1)).toNat = (lists l j).toNat + 72 * capacity l j :=
  advance_nat h (list_budget (Nat.le_of_lt h))

theorem list_span (h : j ≤ count l) :
    0xc0000 ≤ (lists l j).toNat ∧ (lists l j).toNat ≤ 0xfcf000 ∧
    (lists l j).toNat % 8 = 0 := by
  have hi := (list_budget h).trans (budget_le h)
  induction j with
  | zero => rw [lists]; decide
  | succ j ih =>
    have prev := ih (by omega) ((list_budget (show j ≤ count l by omega)).trans
      (budget_le (show j ≤ count l by omega)))
    rw [list_step h] at hi ⊢
    omega

theorem room (lo : 2 ≤ j) (hi : j < count l) :
    (((lists l j).truncate 32).zeroExtend 64).ult
      (((limit l j (lists l j)).truncate 32).zeroExtend 64) = true := by
  have cap := cap_pos lo hi
  have bound := (list_span (show j+1 ≤ count l from hi)).2.1
  rw [list_step hi] at bound
  simp only [BitVec.ult,decide_eq_true_eq,BitVec.zeroExtend,BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,limit,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    w,BitVec.toNat_ofNat]
  omega

end Alias29.U2752.LogHeap
