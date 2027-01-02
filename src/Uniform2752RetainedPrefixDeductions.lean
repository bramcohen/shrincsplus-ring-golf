import Uniform2752RetainedPrefixPriorCount

/-! Verify exclusions on the original identifiers. The chronological
argument uses the same set pulled back to the numerical order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {I X : Type} [Fintype X] [DecidableEq X] {n q u : ℕ}
    (p : X → Interval) (pick : X → I → Fin q)
    (base : X → ℚ) (edge : X → X → ℚ)
    (e : Fin n ≃ X) (D : Finset I)

def latest (i : I) (y x : X) : Prop :=
  e.symm y < e.symm x ∧ pick y i = pick x i ∧
    ∀ z, e.symm y < e.symm z → e.symm z < e.symm x → pick z i ≠ pick x i

structure Deduction (x : X) (R : Finset X) : Prop where
  past : ∀ y ∈ R, e.symm y < e.symm x
  inj : ∀ i ∈ D, Set.InjOn (fun y => pick y i) ↑R
  avoid : ∀ i ∈ D, ∀ y ∈ R, pick x i ≠ pick y i

theorem rates_of_deductions (u : ℕ)
    (fixed : ∀ x, (p x).continued = true → 1 / 2^((p x).finish-(p x).start) ≤ base x)
    (fees : ∀ x, (p x).continued = false →
      (p x).src < 2049 ∧ ∃ R : Finset X, ∃ credit : X → ℚ,
      Deduction pick e D x R ∧ (∀ y, 0 ≤ credit y) ∧
      (∀ i ∈ D, ∀ y, latest pick e i y x →
        increment (p y) (p x) ≤ credit y + edge y x * scale (p x)) ∧
      (Local.basicPrice u q (p x).start - R.card + ∑ y, credit y) / scale (p x) ≤ base x) :
    Rates p pick base (fun x y => edge y x) e D u := by
  refine ⟨fun t => fixed _,?_⟩
  intro t no
  obtain ⟨small,R,c,ded,nn,pair,bound⟩ := fees (e t) no
  have mem (r : Fin n) (hr : r ∈ R.image e.symm) : e r ∈ R := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    simpa only [e.apply_symm_apply] using hx
  refine ⟨small,R.image e.symm,c,?_,?_,?_,nn,?_,?_⟩
  · intro r hr
    simpa only [e.symm_apply_apply] using ded.past _ (mem r hr)
  · intro i hi r hr s hs eq
    exact e.injective (ded.inj i hi (mem r hr) (mem s hs) eq)
  · exact fun i hi r hr => ded.avoid i hi _ (mem r hr)
  · intro i hi r hr hit last
    apply pair i hi (e r)
    unfold latest
    rw [e.symm_apply_apply,e.symm_apply_apply]
    refine ⟨hr,hit,?_⟩
    intro z lo up
    simpa only [e.apply_symm_apply] using last (e.symm z) lo up
  simpa only [card_image_of_injective _ e.symm.injective] using bound

#print axioms rates_of_deductions
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
