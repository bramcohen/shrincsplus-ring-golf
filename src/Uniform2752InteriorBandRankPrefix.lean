import Uniform2752InteriorBandRankEnumeration

/-! Extend an observed prefix arbitrarily outside the earlier
sites. The extension agrees with the original on all earlier sites. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {ι Λ : Type} {S : Finset ι}

def extend (e : Fin S.card ≃ ↥S) (fallback : Λ) {k : ℕ}
    (p : Fin k → Λ) (x : ι) : Λ :=
  if h : x ∈ S then
    let j := e.symm ⟨x,h⟩
    if lt : j.val < k then p ⟨j.val,lt⟩ else fallback
  else fallback

theorem extend_at (e : Fin S.card ≃ ↥S) (fallback : Λ) {k : ℕ}
    (p : Fin k → Λ) (i : Fin S.card) (hi : i.val < k) :
    extend e fallback p (e i).val = p ⟨i.val,hi⟩ := by
  simp [extend,(e i).property,hi]

theorem prefix_agrees (rank : ι → ℕ) (unique : Set.InjOn rank S)
    (fallback : Λ) (f : ι → Λ) (i : Fin S.card) :
    let e := enumerate S rank unique
    let labels := fun j => f (e j).val
    ∀ x ∈ S, rank x < rank (e i).val →
      extend e fallback (pre labels i.val i.isLt.le) x = f x := by
  intro e labels x hx lt
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
  have eq : (e j).val = x := congrArg Subtype.val hj
  rw [← eq] at lt ⊢
  have h : j < i := (earlier S rank unique).mp lt
  exact extend_at e fallback _ j h

#print axioms prefix_agrees
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels
