import Uniform2752LargeSweepJoined
import Uniform2752LargeSweepWhole

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X Y S L : Type} [Fintype X] [DecidableEq X] [Fintype L]
open scoped Classical

/-- Every realized term needs just one record estimate for its fixed
contacts, even when several terms yield the same site set. -/
theorem event_price (E : X → X → Prop) (all : List (Root X)) (b P : X → ℚ)
    (e : X → X → ℚ) (hb : ∀ x, 0 ≤ b x) (he : ∀ x y, 0 ≤ e x y)
    (price : ∀ y, b y + (all.map fun v => ∑ x, v.a x * v.edge x y).sum ≤ P y)
    (select : ∀ v ∈ all, ∀ J, acquire v.coeff P J ≤ v.H * ∏ x ∈ J, v.a x)
    {us : List (Root X)} (sub : us.Sublist all) (common : ∀ v ∈ us, v.edge = e)
    (I : Finset Y) (w : Y → ℚ) (T : Y → Finset X) (R : Finset X)
    (hw : ∀ y ∈ I, 0 ≤ w y) (ok : ∀ y ∈ I, covered E (T y) us.reverse)
    (terminal : ∀ y ∈ I, R ⊆ T y)
    (outside : ∀ y ∈ I, ∀ A, realizable (T y) us.reverse A → Disjoint A R)
    (estimate : ∀ A, Disjoint A R → (∃ y ∈ I, realizable (T y) us.reverse A) →
      ∃ q : RecordProcess S L X E b e R A,
        (∑ y ∈ I, if A ∪ R ⊆ T y then w y else 0) ≤ q.total) :
    ∑ y ∈ I, w y ≤ (us.map Root.H).prod * ∏ x ∈ R, P x := by
  apply (mass_cover E us.reverse I w T R hw ok terminal outside).trans
  refine records_price (S := S) (L := L) all P hb he price select sub common _ ?_ ?_
  · intro A hd
    simp [contactMass,hd]
  · intro A hd
    by_cases h : ∃ y ∈ I, realizable (T y) us.reverse A
    · obtain ⟨q,hq⟩ := estimate A hd h
      right
      refine ⟨q,le_trans ?_ hq⟩
      refine sum_le_sum fun y hy => ?_
      by_cases cond : A ∪ R ⊆ T y
      · by_cases possible : realizable (T y) us.reverse A <;>
          simp [cond,possible,hd,hw y hy]
      · simp [cond]
    · left
      have impossible : ∀ y ∈ I, ¬ realizable (T y) us.reverse A :=
        fun y hy hp => h ⟨y,hy,hp⟩
      exact le_of_eq (sum_eq_zero fun y hy => by simp [impossible y hy])

#print axioms event_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
