import Uniform2752FinalPLedgerP
import Uniform2752FinalPSchedule
import Alias29ColumnStopped
import Uniform2752FinalPWindow
import Uniform2752FinalPMarks
import Uniform2752FinalPAverage
import Uniform2752FinalPMeanCap
import Uniform2752FinalPInterval
import Uniform2754FinalPStrong
import Alias29ExternalLedger
import Uniform2752FinalPRowTape
import Uniform2754FinalPReplay
import Uniform2754FinalPLocal
import Uniform2752FinalPEarlyLP
import Uniform2752FinalPCleanLP
import Uniform2752FinalPWeak
import Uniform2752FinalPScan
import Uniform2754FinalPCases
import Uniform2754FinalPPostedCap
import Uniform2754FinalPFixedCost
import Uniform2754FinalPReg
import Uniform2754FinalPSetFlags
import Uniform2754FinalPPay
import Uniform2754FinalWeak
import Tight
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
theorem weakScheduleLP (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H)
  (hK : InScanH H P) {aL dL : ℚ} (L : External.LedgerP actualLaw largeLaw aL dL)
  {d B : ℚ} (F : Final2754P.ShortWeak P d B)
  (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 2^127) :
  ∃ w, ∀ {Msg : Type} [Fintype Msg] [DecidableEq Msg] {f : Failures}
    (h : usable f) (v : Wide.Scan2754P.Input P) (a : Adv Salt Msg Answer) (n : ℕ), n ≤ 2^41 →
    quote q (Wide.Scan2754P.game P (Wide.data h) v) a (2^40) w +
     (1-(Wide.Scan2754P.tries P h v.t)^n) ≤ 3*allowanceAt q := by
 obtain ⟨w,small,large,size⟩ : ∃ w : Row, (q ≤ 2^48 → w.cap = 8) ∧
   (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q ∧ q ≤ w.hi) ∧ 2^40+w.cap ≤ Weak.Nmax := by
  by_cases h : q ≤ 2^48
  · exact ⟨Sm.w, fun _ => rfl, fun _ => by omega, by decide +kernel⟩
  obtain ⟨z,hz,l,r⟩ := tightCovered q (by omega) hi
  have := (PrefixMean.numeric z hz).1
  exact ⟨z,fun _ => by omega,fun _ => ⟨hz,l,r⟩,by unfold Weak.Nmax;omega⟩
 refine ⟨w,?_⟩
 intro Msg _ _ f h v a n hn
 refine le_trans (add_le_add (Wide.Scan2754P.fixedCost P (Wide.data h) v a q w ?_) le_rfl)
  (Final2754P.weak_total P F _ (Strong2754P.cleanLP hE P hK L) size
    (Final2754P.Interval.early_limit hS P hK _ (Strong2754P.cleanLP hE P hK L) q lo w
      (fun b => ⟨(large b).1,(large b).2.1⟩))
    (Final2754.retry_limit lo (Wide.Scan2754P.once P h v.t hK) hn))
 by_cases b : q ≤ 2^48
 · rw [Final2754.earlyCharge,if_pos b]
   exact Wide.Scan2754P.short P _ _ _ _ _ (small b) b
 · obtain ⟨hw,_,up⟩ := large (by omega)
   exact Wide.Scan2754P.reg P _ _ _ _ _ hw (by omega) up
#print axioms weakScheduleLP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
