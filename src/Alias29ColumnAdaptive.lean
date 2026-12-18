import Alias29ColumnSplice
import Alias29ColumnFull
import Alias29ColumnStitchMerge
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame msg tab footprint

variable (choose : Hash → BitVec 256 → Option Answer) (D : Finset Query)
theorem adapted (g : Hash) {γ : Type} (k : Hash → ProbComp γ)
    (hk : ∀ h h', (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h']) :
    𝒮[tableDraw D >>= fun h => k (splice g (extend D ∅ h))] =
    𝒮[SF (choose g) >>= fun fib => ST (choose g) >>= fun T => k (mergeH g fib T)] := by
  have eq (h h' : Hash) (e : ∀ q ∈ D, h q = h' q) : 𝒮[k (splice g h)] = 𝒮[k (splice g h')] := by
    apply hk
    intro q hq
    unfold splice stitch
    split
    · exact e q hq
    · rfl
  rw [hash_split (choose g) D (fun h => k (splice g h)) eq]
  simp only [splice_merge]
  exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (probFailure_tableDraw D) _

theorem adaptive (a : Player) (ok : Experiment.domain (machinePrograms candidate) a ⊆ D) :
    𝒮[experiment (machinePrograms candidate) a] =
      𝒮[tableDraw D >>= fun g => SF (choose (extend D ∅ g)) >>= fun fib =>
        ST (choose (extend D ∅ g)) >>= fun T =>
        TS (coinBound (chargedGame a)) >>= fun tp =>
          pure (execute (mergeH (extend D ∅ g) fib T) tp (chargedGame a) 0)] := by
  let p := chargedGame a
  let k := fun h => simulateQ (fixed h) p
  have hk : ∀ h h' : Hash, (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h'] := by
    intro h h' e
    unfold k
    rw [agree p h h' (fun q hq => e q (ok hq))]
  rw [experiment,← shared_count_eq_counted,shared_eager _ D ok]
  have e := absorbs_unique (absorbs_tableDraw D) (absorbs_double (absorbs_tableDraw D)) k hk
  simp only [doubled,bind_assoc,pure_bind] at e
  refine e.trans ?_
  apply evalSPMF_bind_congr'
  intro g
  refine (adapted choose D (extend D ∅ g) k hk).trans ?_
  apply evalSPMF_bind_congr'
  intro fib
  apply evalSPMF_bind_congr'
  intro T
  exact withCoins _ _ p 0 (Nat.zero_add _).le
#print axioms adaptive
end
end Short2755.Primary.RootGame.Alias29.External.Projection
