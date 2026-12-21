import Uniform2754IncompleteSeedRoll
import Uniform2754IncompleteSeedFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

theorem swap (f : ℕ → ℕ → ℚ) (h : ℕ) :
    (∑ i ∈ range (h+1), ∑ j ∈ range (h-i+1), f i j) =
    ∑ j ∈ range (h+1), ∑ i ∈ range (h-j+1), f i j := by
  rw [sum_sigma' (σ:=fun _ : ℕ => ℕ),sum_sigma' (σ:=fun _ : ℕ => ℕ)]
  refine sum_bij' (fun x _ => ⟨x.2,x.1⟩) (fun x _ => ⟨x.2,x.1⟩) ?_ ?_
    (by intros; rfl) (by intros; rfl) (by intros; rfl)
  all_goals
    intro a ha
    simp only [mem_sigma,mem_range] at ha ⊢
    omega

theorem commute (F : ℕ → ℕ → ℚ) (d k h : ℕ) :
    conv d (roll F k) h =
      ∑ n ∈ range (h+1), ∑ i ∈ range (n+k+1), ∑ m ∈ range 16,
        table k n m i * conv d (conv (failedSlots m).length (F i)) (h-n) := by
  rw [conv]
  simp only [roll,mul_sum]
  rw [swap]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  conv_rhs => rw [conv,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Nat.sub_right_comm h j n,mul_left_comm]

theorem unpaid_eq (k h : ℕ) (cap : k+h ≤ 28) :
    (unpaidWords flat k h : ℚ) = roll (roll tailCost) k h := by
  rw [unpaidWords,roll_eq _ _ _ _ _ cap]
  unfold roll
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro m _
  congr 1
  rw [conv,conv]
  apply sum_congr rfl
  intro j hj
  have small : i+(h-n-j) ≤ 28 := by
    simp only [mem_range] at hn hi hj
    omega
  dsimp only
  rw [roll_eq _ _ _ _ _ small]
  rfl

#print axioms commute
#print axioms unpaid_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
