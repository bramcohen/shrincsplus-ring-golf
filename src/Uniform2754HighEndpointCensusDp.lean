import Uniform2754HighEndpointProfileRow
import Uniform2754ChainLateProofDpBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical
namespace Link

open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open scoped Classical
noncomputable section

/-- UNTESTED. `CensusMass` against the published per-profile masses `dpMass`, at every projected
cell and for every choice of `coarse`: the census is at most `dpMass` by `census_le_dpMass`
(dates 26 to 35 of `Cell` are in the range `12 <= j < 44` that lemma needs). Only the census
inequality; `ProfileFits` and the evaluation of `dpMass` are not touched. -/
theorem censusMass_of_dpMass (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop) (coarse : Profile → Bool) :
    CensusMass proj (fun k n j p => StopCover.dpMass k n j coarse p) := by
  intro k e j m hc hp hj p hpg
  have h12 : 12 ≤ j := by unfold Cell at hc; omega
  exact StopCover.census_le_dpMass k (Nat.succ_pos e) h12 hj coarse p hpg

#print axioms censusMass_of_dpMass
end
end Link
end Forest.Physical
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
