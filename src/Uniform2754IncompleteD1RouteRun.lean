import Uniform2754IncompleteD1RouteKey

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

namespace RouteAudit
variable (a : RouteAudit)

def run (w x : ℕ) := Scatter.packed w a.source.length a.shifts.length a.selector x

theorem applyOpen {r : Row} {t : ℕ} (op : closing r t = false)
    (p : Price) (f : State → ℚ) (s : State) (h : ℕ) (v : Move)
    (phase : a.phase = t%4) (bucket : a.bucket = routeBucket s.center v.check)
    (keep : a.keep = h) (check : a.check = routeCheck s.center v.check)
    (ok : a.valid = true) {w x b : ℕ} (hw : 0 < w) (hb : b ≤ w)
    (src : _root_.Uniform2754.SideEval.Wide.guard w a.source.length b x = true)
    (cap : Scatter.weightSum a.shifts.length a.selector * 2^b < 2^w) :
    (∑ i ∈ range a.source.length, (digit w i x : ℚ) *
      routedPay p r t f s h v (a.source.getD i {})) =
      ∑ d ∈ range a.dest.length, (digit w d (a.run w x) : ℚ) *
        f (masked (target r t s {} v) (a.dest.getD d {})) := by
  have pay (i : ℕ) :
      routedPay p r t f s h v (a.source.getD i {}) =
        ((a.paths i).map (maskPay p r t f (target r t s {} v))).sum := by
    rw [keyPay,paths,phase,bucket,keep,check]
  simp only [pay]
  refine (a.table ok).payment hw hb src cap _ (fun d =>
    f (masked (target r t s {} v) (a.dest.getD d {}))) ?_
  intro i hi _ m hm
  have e : a.dest.getD ((a.table ok).index m) {} = m.sort := (a.found ok i hi m hm).2
  simp only [maskPay,op,Bool.false_eq_true,if_false,e]

#print axioms applyOpen
end RouteAudit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
