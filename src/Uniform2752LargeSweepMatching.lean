import Uniform2752LargeSweepStep

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

theorem Root.step_le (v : Root X) (K L : Finset X → ℚ) (u : ℚ)
    (le : ∀ R, K R ≤ u * L R) (R : Finset X) :
    v.step K R ≤ u * v.step L R := by
  unfold Root.step
  rw [mul_sum]
  refine sum_le_sum fun f _ => ?_
  rw [← mul_assoc,mul_sum]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun U _ => ?_) (edges_nonneg v R f)
  split
  · rw [mul_left_comm u]
    exact mul_le_mul_of_nonneg_left (le _) (v.hc U)
  · simp

/-- Oldest first. The continuation is evaluated on every residual
nonhead set, including sites with their own outgoing edges. -/
def matchingSum : List (Root X) → (Finset X → ℚ) → Finset X → ℚ
  | [], K => K
  | v :: vs, K => matchingSum vs (v.step K)

def certified : List (Root X) → (X → ℚ) → Prop
  | [], _ => True
  | v :: vs, b => (∀ J, acquire v.coeff b J ≤ v.H * ∏ x ∈ J, v.a x) ∧
      certified vs (v.raise b)

def finalBase : List (Root X) → (X → ℚ) → X → ℚ
  | [], b => b
  | v :: vs, b => finalBase vs (v.raise b)

theorem matching_aux (vs : List (Root X)) (b : X → ℚ) (hb : ∀ x, 0 ≤ b x)
    (ok : certified vs b) (R : Finset X) (u : ℚ) (hu : 0 ≤ u) (K : Finset X → ℚ)
    (le : ∀ T, K T ≤ u * plain b T) :
    matchingSum vs K R ≤ u * (vs.map Root.H).prod * plain (finalBase vs b) R := by
  induction vs generalizing b u K with
  | nil => simpa [matchingSum,finalBase] using le R
  | cons v vs ih =>
    rw [matchingSum,List.map_cons,List.prod_cons,← mul_assoc,finalBase]
    refine ih (v.raise b) (fun y => add_nonneg (hb y) ?_) ok.2 (u*v.H)
      (mul_nonneg hu v.hh) (v.step K) ?_
    · exact sum_nonneg fun x _ => mul_nonneg (v.ha x) (v.hd x _)
    · intro T
      rw [mul_assoc]
      exact (v.step_le K _ u le T).trans
        (mul_le_mul_of_nonneg_left (v.step_bound b hb ok.1 T) hu)

theorem matching_bound (vs : List (Root X)) (b : X → ℚ) (hb : ∀ x, 0 ≤ b x)
    (ok : certified vs b) (R : Finset X) :
    matchingSum vs (plain b) R ≤ (vs.map Root.H).prod * plain (finalBase vs b) R := by
  simpa only [one_mul] using matching_aux vs b hb ok R 1 zero_le_one (plain b) (fun _ => by simp)

#print axioms matching_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
