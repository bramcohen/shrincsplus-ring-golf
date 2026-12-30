import Uniform2752InteriorHistoryRecords

/-! Build the matching directly from the prefix function. A marker
can supply only the next contact on its own label. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Plan
open Finset Labels.Replay
open scoped Classical
noncomputable section
set_option autoImplicit false
variable {ι ρ Λ : Type} [LinearOrder ρ] {M : Model ι ρ} {I : Finset ρ}
    {p : M.Plan I}

def fromLatest (rank : ι → ℕ) (inj : Set.InjOn rank p.present)
    (f : ι → Λ) (heads : Finset ι) (sub : heads ⊆ p.present) (tail : ι → ι)
    (prev : ∀ y ∈ heads, latest p.present rank y f (f y) = some (tail y)) : p.Records Λ where
  rank := rank
  unique := inj
  label := f
  heads := heads
  sub := sub
  tail := tail
  earlier y hy := (latest_spec (prev y hy)).2.1
  same y hy := (latest_spec (prev y hy)).2.2.1
  last y hy := (latest_spec (prev y hy)).2.2.2

theorem Records.replay (r : p.Records Λ)
    (root : ∀ y ∈ r.heads, ∃ t ∈ I, M.root (r.tail y) = some t ∧
      r.tail y ∈ p.terms t ∧ M.allowed t y)
    {y : ι} (hy : y ∈ r.heads) {f : ι → Λ}
    (pre : agrees p.present r.rank y f r.label) :
    latest p.present r.rank y f (r.label y) = some (r.tail y) := by
  obtain ⟨t,ht,_,mem,_⟩ := root y hy
  rw [latest_agrees pre]
  exact latest_eq r.unique (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem⟩))
    (r.earlier y hy) (r.same y hy) (r.last y hy)

#print axioms Records.replay
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Plan
