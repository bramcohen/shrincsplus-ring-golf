import Uniform2752MarkedPeak
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

/-- Cumulative history charges at a fixed endpoint price. -/
def cumulative {X : Type} (S : Finset X) (m : X → ℕ) (price : X → ℚ) (a : ℕ) : ℚ :=
  ∑ x ∈ S.filter (fun x => m x ≤ a), price x

/-- A difference is valid because both terms use the same price. -/
theorem bracket_sum {X : Type} (S : Finset X) (m : X → ℕ) (price : X → ℚ)
    {D : Finset ℕ} {a e : ℕ} (ha : a ∈ D) (lt : a < e)
    (prev : ∀ f ∈ D, f < e → f ≤ a) :
    ∑ x ∈ S.filter (fun x => bracket D (m x) e), price x =
      cumulative S m price e - cumulative S m price a := by
  classical
  letI : DecidableEq X := Classical.typeDecidableEq X
  let lo := S.filter fun x => m x ≤ a
  let hi := S.filter fun x => m x ≤ e
  have sub : lo ⊆ hi := by
    intro x hx
    obtain ⟨mem,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,h.trans lt.le⟩
  have setEq : S.filter (fun x => bracket D (m x) e) = hi \ lo := by
    ext x
    simp only [hi,lo,mem_filter,mem_sdiff,bracket_iff ha lt prev,not_and,not_le]
    tauto
  rw [setEq]
  apply eq_sub_of_add_eq
  exact sum_sdiff (f := price) sub

theorem first_bracket_sum {X : Type} (S : Finset X) (m : X → ℕ) (price : X → ℚ)
    {D : Finset ℕ} {e : ℕ} (first : ∀ f ∈ D, e ≤ f) :
    ∑ x ∈ S.filter (fun x => bracket D (m x) e), price x = cumulative S m price e := by
  have iff (x : X) : bracket D (m x) e ↔ m x ≤ e :=
    ⟨And.left,fun h => ⟨h,fun f hf _ => first f hf⟩⟩
  simp only [iff,cumulative]

#print axioms bracket_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
