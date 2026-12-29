import Uniform2752InteriorBandMatchPlan

/-! A last-record relation supplies the injectivity required by
the matching. Distinct sites may tie in date but never in rank. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Plan
open Finset
set_option autoImplicit false

variable {ι ρ Λ : Type} [LinearOrder ρ] {M : Model ι ρ} {I : Finset ρ}
    {p : M.Plan I}

structure Records (p : M.Plan I) (Λ : Type) where
  rank : ι → ℕ
  unique : Set.InjOn rank p.present
  label : ι → Λ
  heads : Finset ι
  sub : heads ⊆ p.present
  tail : ι → ι
  earlier : ∀ y ∈ heads, rank (tail y) < rank y
  same : ∀ y ∈ heads, label (tail y) = label y
  last : ∀ y ∈ heads, ∀ z ∈ p.present, rank (tail y) < rank z →
    rank z < rank y → label z ≠ label y

omit [LinearOrder ρ] in
theorem Records.inject (r : p.Records Λ) : Set.InjOn r.tail r.heads := by
  intro y hy z hz eq
  have lab := (r.same y hy).symm.trans ((congrArg r.label eq).trans (r.same z hz))
  rcases lt_trichotomy (r.rank y) (r.rank z) with h|h|h
  · exact (r.last z hz y (r.sub hy) (eq ▸ r.earlier y hy) h lab).elim
  · exact r.unique (r.sub hy) (r.sub hz) h
  exact (r.last y hy z (r.sub hz) (eq.symm ▸ r.earlier z hz) h lab.symm).elim

def Records.sources (r : p.Records Λ)
    (root : ∀ y ∈ r.heads, ∃ t ∈ I, M.root (r.tail y) = some t ∧
      r.tail y ∈ p.terms t ∧ M.allowed t y) : p.Sources :=
  ⟨r.heads,r.tail,r.sub,r.inject,root⟩

#print axioms Records.inject
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Plan
