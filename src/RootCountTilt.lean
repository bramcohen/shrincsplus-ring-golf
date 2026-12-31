import RootFitsModel
import RootEarlyBind
import RootCountSingle
import RootFitsLayout
namespace Short2755.Primary.RootGame.CountCert
open Windows RateAudit Finset FitsCert Distinct ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K]
structure Process (L : Layout J K) where
 step : K → (J → Choice → ℚ) → ℚ
 u : K → ℚ
 ok : ∀ k, 0 ≤ u k ∧ u k ≤ 1
 law : ∀ k f, step k f = u k * (L.draws k).ev (fun j => umean Choice (f j))
variable {L : Layout J K} (B : Process L) (r : Row)
variable (hr : r ∈ tightTable)
include hr
end
end Short2755.Primary.RootGame.CountCert
