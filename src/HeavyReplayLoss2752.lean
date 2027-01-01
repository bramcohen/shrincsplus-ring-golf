import HeavyColumn2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def roundingAllowance (n : ℕ) : ℕ :=
  (n+1)^3 * 256 * Nat.choose 23 9 * 512 * 33 * 5

def replayLoss (r : Row) (cut : ℕ) : ℕ → ℚ
  | 0 => 0
  | t+1 =>
    let x := replayLoss r cut t + dropMass r cut t
    if x = 0 then 0 else (⌈growth r t * x⌉ : ℤ) + (roundingAllowance r.lanes : ℚ)

theorem replay_pay (r : Row) (cut t : ℕ) :
    growth r t * (replayLoss r cut t + dropMass r cut t) ≤ replayLoss r cut (t+1) := by
  rw [replayLoss]
  dsimp only
  split
  · next h => rw [h,mul_zero]
  · exact (Int.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

def reverseCap (r : Row) : ℕ → ℚ
  | 0 => 2
  | u+1 => reverseCap r u * growth r (r.last-u)

theorem reverse_nn (r : Row) (u : ℕ) : 0 ≤ reverseCap r u := by
  induction u with
  | zero => norm_num [reverseCap]
  | succ u ih => exact mul_nonneg ih (growth_nn _ _)

def replayBudget (r : Row) (cut : ℕ) : Budget r cut where
  growth := growth r
  B t := reverseCap r (r.last+1-t)
  Z := replayLoss r cut
  zero := rfl
  finish := by rw [Nat.sub_self,reverseCap]
  nn t _ := reverse_nn _ _
  back t ht := by
    rw [show r.last+1-t = r.last-t+1 by omega,reverseCap,
      show r.last-(r.last-t)=t by omega,Nat.add_sub_add_right]
  pay t _ := replay_pay _ _ _

theorem replay_loss (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j) (cut : ℕ) :
    let r := rowFor k n j
    let Y := paidCell (n:=n) r cut
    (∑ z : Cell n, (max (Y z) (2^256 * mass k hn hj z.val) - Y z)) ≤
      2 * replayLoss r cut (j+1) :=
  dual_loss k hn hj lo (replayBudget (rowFor k n j) cut)
    (funded_of_growth _ (step_growth _))

#print axioms replay_pay
#print axioms reverse_nn
#print axioms replay_loss
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
