import RootCountAppend
import RootEarlyBind
import RootCountSingle
import RootFitsModel
import RootFitsLayout
namespace Short2755.Primary.RootGame.CountCert
open Windows RateAudit Finset FitsCert Distinct ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K]
def posterior (ν : Law K) (w : K → ℚ) (hw : ∀ k, 0 ≤ w k) (hm : 0 < ν.ev w) :
    Law K where
 wt k := ν.wt k * w k / ν.ev w
 pos k := div_nonneg (mul_nonneg (ν.pos k) (hw k)) hm.le
 unit := by rw [←sum_div]; exact div_self hm.ne'
structure Process (L : Layout J K) where
 step : K → (J → Choice → ℚ) → ℚ
 u : K → ℚ
 ok : ∀ k, 0 ≤ u k ∧ u k ≤ 1
 law : ∀ k f, step k f = u k * (L.draws k).ev (fun j => umean Choice (f j))
variable {L : Layout J K} (B : Process L) (r : Row)
def Prob (k : K) := B.u k ^ (2^40+r.cap)
def updated (hm : 0 < L.ν.ev (Prob B r)) : Layout J K :=
 { L with ν := posterior L.ν (Prob B r) (fun k => pow_nonneg (B.ok k).1 _) hm }
variable (hr : r ∈ tightTable)
include hr
end
end Short2755.Primary.RootGame.CountCert
