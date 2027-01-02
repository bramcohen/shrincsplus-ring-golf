import Uniform2754IncompleteD1RouteKey
import Uniform2754IncompleteD1OpenBank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
open Finset
open scoped Classical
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

end RouteAudit
end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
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

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.D1.Fresh (Scatter)
set_option Elab.async false

theorem openRoom {phase a i w b : ℕ} (hp : phase < 3) (ha : a ≤ activeLimit phase)
    (hi : i < 7+2*a) (pad : 12+b ≤ w) :
    let e := openCell phase a i
    Scatter.weightSum e.shifts.length e.selector * 2^b < 2^w := by
  have valid := openCellValid hp ha hi
  rw [RouteAudit.valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at valid
  have le := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pad
  rw [pow_add] at le
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right valid.1.1 (by positivity)) le

def openOut (r : Row) (t : ℕ) (f : State → ℚ) (s : State) (a h w x : ℕ) (v : Move) :=
  let i := routeNumber a s.center h v.check
  let e := openCell (t%4) a i
  let dest := maskDict (t%4+1) (cellDest a i)
  ∑ d ∈ range dest.length, (digit w d (e.run w x) : ℚ) *
    f (masked (target r t s {} v) (dest.getD d {}))

theorem openModeSum {r : Row} {t : ℕ} (op : closing r t = false)
    (p : Price) (f : State → ℚ) (s : State) (a h j : ℕ)
    (ha : a ≤ activeLimit (t%4)) (le : a ≤ s.center) (keep : h ≤ a)
    (all : ∀ v ∈ uniformMoves r t s (j+h), v.weight ≠ 0 → v.check = .old → h = a)
    {w x b : ℕ} (pad : 12+b ≤ w) (src : _root_.Uniform2754.SideEval.Wide.guard w (maskDict (t%4) a).length b x = true) :
    let ms := maskDict (t%4) a
    (∑ l ∈ range ms.length, (digit w l x : ℚ) * maskModes p r t f s (ms.getD l {}) h j) =
      ((uniformMoves r t s (j+h)).map fun v =>
        (v.weight : ℚ) / 2^v.shift * openOut r t f s a h w x v).sum := by
  have hp : t%4 < 3 ∧ t ≠ r.last := by
    simp [closing] at op
    exact ⟨by omega,op.2⟩
  have eq := maskBatch p r t f s h j (maskDict (t%4) a).length
    (fun i => (maskDict (t%4) a).getD i {}) (fun i => digit w i x) (openOut r t f s a h w x)
    (fun v hv nz => bankOpen op p f s a h v ha le keep (all v hv nz)
      (by omega) (by omega) src (openRoom hp.1 ha
        (routeNumberSpec (by unfold activeLimit at ha; split at ha <;> omega) le keep v.check (all v hv nz)).1 pad))
  rw [if_neg (by simp [hp.2])] at eq
  exact eq

end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
