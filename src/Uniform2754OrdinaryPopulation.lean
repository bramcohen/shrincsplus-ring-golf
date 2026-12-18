import Uniform2754OrdinaryOpenPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {H X : Type} [DecidableEq H]

def groupPrice (rule : ℕ → ℕ → Move) (A : X → H → ℕ → Prop) (F : Finset X → Finset H → ℚ) :
    ℕ → ℕ → Finset H → ℕ → Finset H → Finset X → ℚ
  | 0,_,_,_,V,P => F P V
  | n+1,h,S,k,V,P =>
    if k=0 then F P V else
    match rule h k with
    | .stop => F P V
    | .draw =>
      ∑ i ∈ S, ∑ j ∈ levels.filter (fun j => 0 < j ∧ j ≤ h),
        ((min j k : ℕ):ℚ)/k * groupPrice rule A F n h (S.erase i) (k-j) (insert i V)
          (P.filter fun x => A x i j)
    | .split c =>
      if k ≤ c*h then
        ∑ U ∈ S.powerset.filter (fun U => U.card ≤ c),
          let R := P.filter fun x => ∀ i ∈ U,A x i h
          if k ≤ U.card*h then F R (V ∪ U)
          else groupPrice rule A F n (lower h) (S \ U) (k-U.card*h) (V ∪ U) R
      else F P V

theorem distributeSplit (S : Finset H) (B : H → Prop) (c : ℕ) (g : Finset H → ℚ) :
    (∑ U ∈ ((S.filter B).powerset.filter fun U => U.card ≤ c),g U) =
    ∑ U ∈ S.powerset.filter (fun U => U.card ≤ c), if ∀ i ∈ U,B i then g U else 0 := by
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext U
  simp only [mem_filter,mem_powerset,subset_iff]
  grind

theorem populationSum (rule : ℕ → ℕ → Move) (A : X → H → ℕ → Prop)
    (F : X → Finset H → ℚ) (G : X → ℚ)
    (n h : ℕ) (S : Finset H) (k : ℕ) (V : Finset H) (P : Finset X) :
    (∑ x ∈ P,expanded rule (A x) (F x) n h S k V * G x) =
      groupPrice rule A (fun R U => ∑ x ∈ R,F x U * G x) n h S k V P := by
  induction n generalizing h S k V P with
  | zero => simp only [expanded,groupPrice]
  | succ n ih =>
    simp only [expanded,groupPrice]
    by_cases z : k=0
    · simp only [if_pos z]
    simp only [if_neg z]
    cases rule h k with
    | stop => rfl
    | draw =>
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      by_cases m : 0 < j ∧ j ≤ h
      · simp only [m.1,m.2,true_and,if_true,←ih,sum_filter,mul_sum,mul_ite,mul_zero,mul_assoc]
      simp [←and_assoc,m]
    | split c =>
      simp only
      by_cases cap : k ≤ c*h
      · simp only [if_pos cap,distributeSplit,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro U _
        by_cases b : k ≤ U.card*h
        · simp only [if_pos b,sum_filter,ite_mul,zero_mul]
        simp only [if_neg b,←ih,sum_filter,ite_mul,zero_mul]
      simp only [if_neg cap]
#print axioms populationSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
