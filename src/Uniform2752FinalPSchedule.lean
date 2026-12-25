import Uniform2752LedgerCore
import Uniform2752FinalPFixedRow
import Uniform2752FinalPClean
import Uniform2752FinalPWeak
import Uniform2754FinalPCases
import Uniform2752FinalPInterval
import Uniform2752FinalPScan
import Uniform2754FinalPReg
import Uniform2754FinalPFixedCost
import Uniform2754FinalPPostedCap
import Uniform2754FinalSchedule
set_option autoImplicit false
/-! Parametric twin of `Uniform2754FinalSchedule`: `strongSchedule` and `weakSchedule` at a
scan point `P` in the interval. The pair `fit`, `ok` is replaced by the interval hypothesis
`hK` and the window budget `b`; the short and weak price bounds are taken from the interval
instance `shortWeak_interval` (`d = 6`, `B = 28688/10000`). `quote` is reused from the old file. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2752P
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
variable {S : _root_.Short2755.Primary.RootGame.Alias29.External.Final2752P.ScanSheet}
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2752 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754
open Short2755.Primary.RootGame.Alias29.Draw2752P (WindowSheet)

theorem strongSchedule (P : _root_.Alias29.U2754.DigestP.Point) (hK : Final2752P.InScan S P)
    {Lb Mb B : ℚ} (b : Final2752P.WindowBudget2 S P Lb Mb B) (W : WindowSheet)
    (link : Final2752P.WindowLink S P W)
    (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 2^127) :
    ∃ L w, Stopped.permitted q L ∧
      ∀ {Msg : Type} [Fintype Msg] [DecidableEq Msg] (v : Spec P) (a : Adv Salt Msg Answer),
        Strong2754.quote q v.game a L w ≤ W.allowance q := by
  by_cases large : 380688 ≤ q
  · obtain ⟨z,hz,l,h⟩ : ∃ z ∈ tightTable, (z.lo ≤ q ∨ z = tightG) ∧ q ≤ z.hi := by
      by_cases short : q ≤ tightG.hi
      · exact ⟨tightG,by simp [tightTable],.inr rfl,short⟩
      obtain ⟨z,hz,l,h⟩ := tightCovered q
        ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge short).le) hi
      exact ⟨z,hz,.inl l,h⟩
    obtain ⟨r,hr⟩ := AllRows.coverage z hz
    refine ⟨2^40,z,.inl rfl,?_⟩
    intro Msg _ _ v a
    exact singleRow P q z hK b W link hr large l hz h v a
  · refine ⟨q,Sm.w,.inr ⟨rfl, by omega⟩,?_⟩
    intro Msg _ _ v a
    have m := Final2754P.short_price P (Final2752P.shortWeak_interval P hK)
      oneKey (fun _ => v.key) q lo (by omega)
      (Final2752P.short_mean P hK (rawAux_of_budget P hK b) oneKey (fun _ => v.key))
    unfold Sm.avg at m
    rw [RootGame.const] at m
    exact (postedShortRaw P (Final2752P.shortWeak_interval P hK) v a q (by omega)).trans m

theorem weakSchedule (P : _root_.Alias29.U2754.DigestP.Point) (hK : Final2752P.InScan S P)
    {Lb Mb B : ℚ} (b : Final2752P.WindowBudget2 S P Lb Mb B) (W : WindowSheet)
    (link : Final2752P.WindowLink S P W)
    (q : ℕ) (lo : 1 ≤ q) (hi : q ≤ 2^127) :
    ∃ w, ∀ {Msg : Type} [Fintype Msg] [DecidableEq Msg] {f : Failures}
      (h : usable f) (v : Wide.Scan2754P.Input P) (a : Adv Salt Msg Answer) (n : ℕ), n ≤ 2^41 →
      Strong2754.quote q (Wide.Scan2754P.game P (Wide.data h) v) a (2^40) w +
        (1-(Wide.Scan2752P.tries P h v.t)^n) ≤ 3*W.allowance q := by
  obtain ⟨w,small,large,size⟩ : ∃ w : Row, (q ≤ 2^48 → w.cap = 8) ∧
      (q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q ∧ q ≤ w.hi) ∧ 2^40+w.cap ≤ Weak.Nmax := by
    by_cases h : q ≤ 2^48
    · exact ⟨Sm.w, fun _ => rfl, fun _ => by omega, by decide +kernel⟩
    obtain ⟨z,hz,l,r⟩ := tightCovered q (by omega) hi
    have := (PrefixMean.numeric z hz).1
    exact ⟨z,fun _ => by omega,fun _ => ⟨hz,l,r⟩,by unfold Weak.Nmax;omega⟩
  refine ⟨w,?_⟩
  intro Msg _ _ f h v a n hn
  have base := Final2752P.clean P hK (rawAux_of_budget P hK b)
  refine le_trans (add_le_add
    (Wide.Scan2754P.fixedCost P (Wide.data h) v a q w ?_) le_rfl)
    (Final2754P.weak_total P (Final2752P.shortWeak_interval P hK) _ base size
      (Final2752P.early_limit P hK _ base q lo w (fun b => ⟨(large b).1,(large b).2.1⟩))
      (Final2754.retry_limit lo (Wide.Scan2752P.once P h v.t hK) hn))
  by_cases b : q ≤ 2^48
  · rw [earlyCharge,if_pos b]
    exact Wide.Scan2754P.short P _ _ _ _ _ (small b) b
  · obtain ⟨hw,_,up⟩ := large (by omega)
    exact Wide.Scan2754P.reg P _ _ _ _ _ hw (by omega) up
#print axioms strongSchedule
#print axioms weakSchedule
end
end Short2755.Primary.RootGame.Alias29.External.Strong2752P