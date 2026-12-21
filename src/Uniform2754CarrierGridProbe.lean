import Uniform2754CarrierGridFields
import Uniform2754ChainRepairFastProbe

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.CarrierGrid
noncomputable section
namespace Coins.Visits

theorem probe_runs {j : Fin 11} {xs : Runs ℕ} (ok : samplesAt j.val = spread xs)
    (S : Set4) (k d R : ℕ) :
    probe (some j) k d S R =
      weighted (_root_.Uniform2754.CarrierGrid.evaluate k d R)
        (_root_.Uniform2754.CarrierGrid.project j.val (flag S) xs) := by
  rw [← exactEval]
  exact sample_eval ok (flag S) k d R

#print axioms probe_runs
end Coins.Visits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
