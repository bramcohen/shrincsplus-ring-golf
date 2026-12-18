import Uniform2754OrdinaryHistoryBands
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 13500
variable {H : Type} [Fintype H] [DecidableEq H]

inductive Move where
  | stop
  | draw
  | split (cap : ℕ)

/-- A strategy sees the remaining credit ceiling and invoice. It can
    stop, draw one witness proportionally or collect an entire top class. -/
def coverage (rule : ℕ → ℕ → Move) (f : H → ℕ) :
    ℕ → ℕ → Finset H → ℕ → ℚ
  | 0,_,_,_ => 1
  | n+1,h,S,k =>
    if k=0 then 1 else
    match rule h k with
    | .stop => 1
    | .draw => drawMass S f h k (coverage rule f n h)
    | .split c =>
      if k ≤ c*h then topMass S f h k c (coverage rule f n (h-1))
      else 1

theorem coveragePaid (rule : ℕ → ℕ → Move) (f : H → ℕ)
    (n h : ℕ) (S : Finset H) (k : ℕ) :
    0 ≤ coverage rule f n h S k ∧
    (k ≤ ∑ i ∈ S,f i → (∀ i ∈ S,f i ≤ h) → 1 ≤ coverage rule f n h S k) := by
  induction n generalizing h S k with
  | zero => simp [coverage]
  | succ n ih =>
    rw [coverage]
    split
    · simp
    rename_i pos
    split
    · simp
    · constructor
      · exact sum_nonneg fun i _ => mul_nonneg (by positivity) (ih h (S.erase i) (k-h)).1
      intro p bounded
      exact drawPaid p (Nat.pos_of_ne_zero pos) bounded fun V v r pay =>
        (ih h V r).2 pay fun i hi => bounded i (v hi)
    split
    · rename_i cap
      constructor
      · apply sum_nonneg
        intro V _
        split
        · exact zero_le_one
        exact (ih _ _ _).1
      intro p bounded
      exact splitPaid p cap bounded (fun V r => (ih _ _ _).1) fun V _ r pay v =>
        (ih _ V r).2 pay fun i hi => Nat.le_sub_one_of_lt (v i hi)
    simp

#print axioms coveragePaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
