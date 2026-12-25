import Uniform2752AskedReads

/-! Section 3.2. The calls of one run lie in the static footprint, so every fact stated on the
footprint also holds for the calls of the run. -/

namespace Uniform2752.Asked
open OracleComp ShrincsGolf Alias29.Contest
set_option autoImplicit false

theorem calls_subset_footprint {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    ∀ q ∈ calls h p, q ∈ footprint (liftM p : OracleComp World α) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro q hq
    exact absurd hq (by simp [calls])
  | query_bind q k ih =>
    intro r hr
    rw [liftM_bind]
    change r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= _)
    rw [mem_footprint_query_inr]
    change r ∈ q :: calls h (k (h q)) at hr
    rcases List.mem_cons.1 hr with e | rest
    · exact Or.inl e
    · exact Or.inr ⟨h q, ih (h q) r rest⟩

#print axioms calls_subset_footprint
end Uniform2752.Asked
