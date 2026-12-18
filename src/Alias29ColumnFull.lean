import Alias29ColumnSplitGame
import Alias29ColumnCoins
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000

def chargedGame (a : Player) := count (game (machinePrograms candidate) a) 0

theorem split_all (dec : BitVec 256 → Option Answer) (D : Finset Query) (a : Player)
    (ok : Experiment.domain (machinePrograms candidate) a ⊆ D) :
    𝒮[experiment (machinePrograms candidate) a] =
      𝒮[tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T =>
        TS (coinBound (chargedGame a)) >>= fun tp =>
          pure (execute (mergeH (extend D ∅ g) fib T) tp (chargedGame a) 0)] := by
  rw [through dec D a ok]
  simp only [SH,bind_assoc,pure_bind]
  apply evalSPMF_bind_congr'
  intro g
  apply evalSPMF_bind_congr'
  intro fib
  apply evalSPMF_bind_congr'
  intro T
  exact withCoins _ _ (chargedGame a) 0 (Nat.zero_add _).le
#print axioms split_all
end
end Short2755.Primary.RootGame.Alias29.External.Projection
