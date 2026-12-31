import ShrinkRolling2752
import Uniform2754HighSourceRollingDyadic
import Uniform2754HighSourceEncodedBook
import Uniform2754HighSourceEncodedSparseBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 22000

def archive : Ledger := eval% (List.range 79).map fun k =>
  (List.range (79-k)).map fun j =>
    let x := max (get (lookup tuned k) j) (get (lookup sparseTuned k) j)
    (x * 256^j + j.factorial - 1) / j.factorial

theorem twoCovered : coverAll sparseTuned archive=true := by decide +kernel
theorem threeCovered : coverAll tuned archive=true := by decide +kernel

theorem noLoss {x : Ledger} (choice : x=sparseTuned ∨ x=tuned)
    (u : Joint.Query) (hu : u.grant.ok) (p : ℕ → ℚ) (pp : ∀ i,0≤p i)
    (L : List Step) {H : ℕ} (small : H ≤ 78) (k : ℕ) :
    Return.score u p (Joint.packed (project (run L (prices x)) H k)) ≤
    Return.score u p (Joint.packed (project (run L (seed (limit archive))) H k)) := by
  apply coveredScore _ u hu p pp L small k
  rcases choice with rfl|rfl
  · exact twoCovered
  exact threeCovered
#print axioms twoCovered
#print axioms threeCovered
#print axioms noLoss
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
