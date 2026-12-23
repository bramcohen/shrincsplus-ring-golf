import Uniform2754IncompleteD1OpenBank
import Uniform2754IncompleteD1RouteRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.D1.Fresh (Scatter)
set_option Elab.async false

theorem nextLimit {phase a i : ℕ} (ha : a ≤ activeLimit phase) (hi : i < 7+2*a) :
    cellDest a i ≤ activeLimit (phase+1) := by
  unfold activeLimit at *
  unfold cellDest
  split_ifs at * <;> omega

theorem bankOpen {r : Row} {t : ℕ} (op : closing r t = false)
    (p : Price) (f : State → ℚ) (s : State) (a h : ℕ) (v : Move)
    (ha : a ≤ activeLimit (t%4)) (le : a ≤ s.center) (keep : h ≤ a)
    (all : v.check = .old → h = a) {w x b : ℕ} (hw : 0 < w) (hb : b ≤ w)
    (src : _root_.Uniform2754.SideEval.Wide.guard w (maskDict (t%4) a).length b x = true)
    (cap : let e := openCell (t%4) a (routeNumber a s.center h v.check)
           Scatter.weightSum e.shifts.length e.selector * 2^b < 2^w) :
    let i := routeNumber a s.center h v.check
    let e := openCell (t%4) a i
    let dest := maskDict (t%4+1) (cellDest a i)
    (∑ l ∈ range (maskDict (t%4) a).length, (digit w l x : ℚ) *
      routedPay p r t f s h v ((maskDict (t%4) a).getD l {})) =
      ∑ d ∈ range dest.length, (digit w d (e.run w x) : ℚ) *
        f (masked (target r t s {} v) (dest.getD d {})) := by
  have hp : t%4 < 3 := by
    simp [closing] at op
    omega
  obtain ⟨hi,check,sel,bucket⟩ := routeNumberSpec (by unfold activeLimit at ha; split at ha <;> omega) le keep v.check all
  exact (openCell (t%4) a (routeNumber a s.center h v.check)).applyOpen op p f s h v
    rfl bucket sel check (openCellValid hp ha hi) hw hb src cap

#print axioms nextLimit
#print axioms bankOpen
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
