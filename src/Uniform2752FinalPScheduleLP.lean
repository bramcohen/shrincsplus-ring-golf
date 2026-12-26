import Uniform2752FinalPLedgerP
import Uniform2752FinalPSchedule
import Uniform2752FinalPFixedRowLP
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

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPSchedule` (on main); changes: the argument `L : External.Ledger actualLaw largeLaw a d` becomes `L : External.LedgerP actualLaw largeLaw a d` (`LedgerP`: the fields of
`External.Ledger` without `reg`; `Uniform2752FinalPLedgerP`), and the declarations are renamed `strongSchedule`→`strongScheduleLP`, `weakSchedule`→`weakScheduleLP`. Statements and proofs are otherwise those of the landed file (they use only
`L.mean`, `L.hc`, `L.hd`, `L.nx`, `L.ny`, `L.localPrice`). Joint satisfiability: as the landed statement; `External.Ledger.toP` gives a `LedgerP` from any `External.Ledger`.
-/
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
theorem strongScheduleLP (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P)
    (cap heavy lin R : ℚ) (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {aL dL : ℚ} (L : External.LedgerP actualLaw largeLaw aL dL)
    (total : aL+dL ≤ cap) (hd : dL ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ aL/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ dL/10^6)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (q : ℕ) (hF : ∀ {Msg : Type} [Fintype Msg] [DecidableEq Msg] (v : Spec P) (a : Adv Salt Msg Answer) (z : Row),
      z ∈ tightTable → HeaderForecast P oneKey (fun _ => v) (fun _ => a) q z R)
    (lo : 1 ≤ q) (hi : q ≤ 2^127) :
    ∃ N w, Stopped.permitted q N ∧
      ∀ {Msg : Type} [Fintype Msg] [DecidableEq Msg] (v : Spec P) (a : Adv Salt Msg Answer),
        quote q v.game a N w ≤ allowanceAt q := by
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
    exact singleRowLP P q z hE hK cap heavy lin R hv R0 L total hd mean regular high v a (hF v a z hz)
      hr large l hz h
  · refine ⟨q,Sm.w,.inr ⟨rfl, by omega⟩,?_⟩
    intro Msg _ _ v a
    have m := Final2754P.short_price P F oneKey (fun _ => v.key) q lo (by omega)
      (Strong2754P.short_meanLP hE P hK L oneKey (fun _ => v.key))
    unfold Sm.avg at m
    rw [RootGame.const] at m
    exact (postedShortRaw P F v a q (by omega)).trans m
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

#print axioms strongScheduleLP
#print axioms weakScheduleLP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
