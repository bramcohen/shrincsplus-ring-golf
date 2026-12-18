import Alias29ColumnStitched
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 120000
set_option maxRecDepth 1500
set_option exponentiation.threshold 10000
attribute [local irreducible] frame msg tab

def doubled (S : ProbComp Hash) : ProbComp Hash :=
  S >>= fun g => S >>= fun h => pure (splice g h)
theorem absorbs_double {D : Finset Query} {S : ProbComp Hash} (s : HashAbsorbs D S) :
    HashAbsorbs D (doubled S) := by
  intro q hq γ k
  simp only [doubled,bind_assoc,pure_bind]
  cases e : frame q with
  | none =>
    simp only [splice_left _ _ e]
    exact s q hq γ (fun g => S >>= fun h => k (splice g h))
  | some key =>
    have h : frame q ≠ none := fun he => Option.some_ne_none _ (e.symm.trans he)
    simp only [splice_right _ _ h]
    rw [swap2]
    apply evalSPMF_bind_congr'
    intro g
    exact s q hq γ (fun h => k (splice g h))
#print axioms absorbs_double
end
end Short2755.Primary.RootGame.Alias29.External.Projection
