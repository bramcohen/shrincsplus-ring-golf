import Uniform2752LargeSweepDonor

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- A stage represents the next prescribed contact. State includes
all earlier records. Labels are summed at fixed state. -/
structure Contact (S L X : Type) [Fintype L] where
  next : S → L → S
  cost : S → L → ℚ
  base : ℚ
  excess : X → ℚ
  split : S → Option X → L → ℚ
  hc : ∀ s l, 0 ≤ cost s l
  hb : 0 ≤ base
  he : ∀ x, 0 ≤ excess x
  hs : ∀ s t l, 0 ≤ split s t l
  capped : ∀ s, ∑ l, split s none l ≤ base
  forced : ∀ s x, ∑ l, split s (some x) l ≤ excess x

variable {S L X : Type} [Fintype L] [DecidableEq X]

def assignments : List (Contact S L X) → S → ℚ
  | [], _ => 1
  | v :: vs, s => ∑ l, v.cost s l * assignments vs (v.next s l)

/-- The base term keeps the source set. Using an excess removes that
source from every subsequent choice. -/
def reuse : List (Contact S L X) → Finset X → ℚ
  | [], _ => 1
  | v :: vs, A => v.base * reuse vs A + ∑ x ∈ A, v.excess x * reuse vs (A.erase x)

/-- Only prefixes with positive charge need an extension. -/
def legal : List (Contact S L X) → S → Finset X → Prop
  | [], _, _ => True
  | v :: vs, s, A =>
    (∀ l, v.cost s l ≤ v.split s none l + ∑ x ∈ A, v.split s (some x) l) ∧
    (∀ l, 0 < v.split s none l → legal vs (v.next s l) A) ∧
    (∀ x ∈ A, ∀ l, 0 < v.split s (some x) l → legal vs (v.next s l) (A.erase x))

theorem assignments_nonneg (vs : List (Contact S L X)) (s : S) : 0 ≤ assignments vs s := by
  induction vs generalizing s with
  | nil => exact zero_le_one
  | cons v vs ih => exact sum_nonneg fun l _ => mul_nonneg (v.hc s l) (ih _)

theorem reuse_nonneg (vs : List (Contact S L X)) (A : Finset X) : 0 ≤ reuse vs A := by
  induction vs generalizing A with
  | nil => exact zero_le_one
  | cons v vs ih =>
    exact add_nonneg (mul_nonneg v.hb (ih _))
      (sum_nonneg fun x _ => mul_nonneg (v.he x) (ih _))

theorem prefix_bound (vs : List (Contact S L X)) (s : S) (A : Finset X)
    (ok : legal vs s A) : assignments vs s ≤ reuse vs A := by
  induction vs generalizing s A with
  | nil => exact le_rfl
  | cons v vs ih =>
    have part (t : Option X) (B : Finset X) (c : ℚ)
        (cap : ∑ l, v.split s t l ≤ c)
        (good : ∀ l, 0 < v.split s t l → legal vs (v.next s l) B) :
        ∑ l, v.split s t l * assignments vs (v.next s l) ≤ c * reuse vs B := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right cap (reuse_nonneg vs B))
      rw [sum_mul]
      refine sum_le_sum fun l _ => ?_
      rcases (v.hs s t l).eq_or_lt with hz | hp
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (ih _ B (good l hp)) hp.le
    rw [assignments,reuse]
    refine le_trans (sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_right (ok.1 l) (assignments_nonneg vs (v.next s l))) ?_
    simp only [add_mul,sum_add_distrib,sum_mul]
    apply add_le_add (part none A v.base (v.capped s) ok.2.1)
    rw [sum_comm]
    exact sum_le_sum fun x hx => part (some x) (A.erase x) _ (v.forced s x) (ok.2.2 x hx)

#print axioms prefix_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
