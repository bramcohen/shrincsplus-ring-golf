import Uniform2752FinalPForecast
import Uniform2752FinalPWindow
import Uniform2752FinalPPoint2752
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch Reentry
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_inScan)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build
open scoped ENNReal
theorem row_tight {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows) : w ∈ tightTable := by
 have hm : w ∈ AllRows.rows.map Prod.fst := List.mem_map.mpr ⟨(w,r),h,rfl⟩
 exact hm
#print axioms row_tight
theorem hF_point2752 {G I J : Type} [Fintype G] [Fintype I] [Fintype J] {q : ℕ} {p : ℚ}
  (u : Window point2752 G I J q p) :
  ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
    batch (conditionalDraw point2752 (u.m k) (u.carry k)) (readHeader point2752 (u.m k) j)
     (2^40+u.row.cap) (fun _ => 0) default) →
    u.trial.tape.ev (sumAt y') ≤ 30980811/151000000000000 :=
 fun y' h => forecast_5713 point2752 point2752_inScan u.row (row_tight u.entry) u.ν u.m u.carry
  u.trial.tape.toLaw y' h
#print axioms hF_point2752
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
