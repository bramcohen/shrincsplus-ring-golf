import ReaderMeasureCylinder2752

/-! One-sided support of the upper cylinder decisions. ReaderMeasureSpace2752. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1900000

variable {D : Finset Query} {J : Type} {l : ℕ} {x y : D → Ans} {K : D → Prop}

def Cylinders.Kept (C : Cylinders J l) (b : J → D) (K : D → Prop) (x : D → Ans) :=
  (∀ j, K (b j)) ∨ ∃ r o, C.success r o ∧
    Cylinders.matchesBlock r (fun j => x (b j)) ∧ ∀ j a, r j = some a → K (b j)

theorem Cylinders.Kept.together {C : Cylinders J l} {b : J → D}
    (kept : C.Kept b K x) (same : ∀ d, K d → x d = y d) :
    C.Together (fun j => x (b j)) (fun j => y (b j)) := by
  rcases kept with allKept | ⟨r,o,ok,matchX,retain⟩
  · exact .inl (funext fun j => same _ (allKept j))
  exact .inr ⟨r,o,ok,matchX,fun j a e => (same _ (retain j a e)).symm.trans (matchX j a e)⟩

namespace Step
variable {A : Type} {R : RowLayout D A} {H : Set D} (s : Step R H l)
    (hb : Bank.book ⊆ D) (P : ∀ a, Paid (R.J a) l) (a : A)

def kept (K : D → Prop) (x : D → Ans) :=
  ∀ t c, s.tag hb a x = some (a,t,c) →
    ((P a).successes t c).Kept (R.block a) K x

theorem of_kept (h : s.kept hb P a K x) (same : ∀ d, K d → x d = y d) :
    s.compatible hb P a x y :=
  fun t c e => (h t c e).together same

#print axioms of_kept
end Step
#print axioms Cylinders.Kept.together
end
end Uniform2752.Reuse.Mask.LogRows
