import Uniform2752FinalPFixedRow
import Uniform2752FinalPClean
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

Restates, at any scan point `P : Alias29.U2754.DigestP.Point` (scan count `P.K = 29*P.h`), the three declarations of
`Uniform2754FinalSchedule.lean`:
* `Strong2754P.quote` (old `:25`): the charge `(sample g a q L row).law.ev (Stopped.charge g a q L row)`; point free, copied as is;
* `Strong2754P.strongSchedule` (old `:32-56`): for every `q` with `1 <= q <= 2^127` there are a limit `N` and a row `w` with
  `Stopped.permitted q N` such that every spec `v : Spec P` and adversary `a` have `quote q v.game a N w <= allowanceAt q`;
* `Strong2754P.weakSchedule` (old `:58-80`): for every such `q` there is a row `w` such that for every `f` with `usable f`, every
  `v : Wide.Scan2754P.Input P`, adversary `a` and `n <= 2^41`:
  `quote q (Wide.Scan2754P.game P (Wide.data h) v) a (2^40) w + (1 - (Wide.Scan2754P.tries P h v.t)^n) <= 3*allowanceAt q`.
The proofs are the old ones with the renames below. The long branch of `strongSchedule` uses `singleRow` of
`Uniform2752FinalPFixedRow` (statement read from that file, matched exactly: arguments `P q w hE hK cap heavy lin R hv R0 L total hd
mean regular high v a hF h low edge hw hi`). The short branch uses `short_price`, `short_mean`, `postedShortRaw`; `weakSchedule`
uses `Wide.Scan2754P.fixedCost`, `weak_total`, `clean`, `early_limit`, `retry_limit`, `Wide.Scan2754P.once`, `short`, `reg`.

Constants that became functions of `P`: `Spec` (`Spec P`), `Wide.Scan2754.Input` (`Wide.Scan2754P.Input P`),
`Wide.Scan2754.game` (`Wide.Scan2754P.game P`), `Wide.Scan2754.tries` (`Wide.Scan2754P.tries P`), `Wide.Scan2754.once`
(`Wide.Scan2754P.once P`, needs `InScanH H P`), `fixedCost`, `short`, `reg` (their `Wide.Scan2754P` twins), `short_price`,
`weak_total`, `ShortWeak` (`Final2754P.*`, with `F : ShortWeak P d B`), `postedShortRaw` (`Strong2754P`, with `F`), `clean`,
`short_mean` (`Uniform2752FinalPClean`), `early_limit` (`Final2754P.Interval`, `Uniform2752FinalPWeak`), `singleRow`.
Literals and point free declarations that stay as in the old file: `380688`, `761376`, `2^40`, `2^41`, `2^48`, `2^127`, `8`, `Sm.w`,
`allowanceAt`, `tightTable`, `tightG`, `tightCovered`, `AllRows.coverage`, `retry_limit`, `earlyCharge`, `Stopped.*`, `Failures`,
`usable`, `Wide.data`, `Weak.Nmax`.

Deviations from a pure rename: (1) the old `fit : Fits room` and `ok : 0 <= room + Draw2754.gain` are replaced by the named
hypotheses below; (2) the bound variable of the existential in `strongSchedule` is called `N` instead of `L`, because `L` is the
ledger hypothesis; (3) the row `z` in `strongSchedule` is chosen inside the proof, so the header forecast is hypothesised for every
`z ∈ tightTable` (as in `postedLongGame` of `Uniform2752FinalPPostedLong`); (4) `q`, `lo`, `hi` are ordinary binders after the
hypotheses instead of `variable`s.

Named hypotheses, the running list (the same names as `Uniform2752FinalPFixedRow`, `Uniform2752FinalPClean`, `Uniform2752FinalPWeak`):
* `hE : MeanCapEnds H` and `hK : InScanH H P`, the acceptance interval (CandidateObligations items 1 and 15), `H` a parameter; both
  schedules use them (`clean`, `short_mean`, `early`); `hK` is also consumed by `Wide.Scan2754P.once`;
* `hS : EndSmaller H` (`weakSchedule` only), the endpoint check consumed by `early_limit`;
* `L : External.Ledger actualLaw largeLaw aL dL`, the ledger data consumed by `early`, `clean`, `short_mean`;
* `hv : Draw2754P.Funded.ValidAt P cap heavy lin`, `R0 : 0 <= R`, `total : aL + dL <= cap`, `hd : dL <= heavy`, `mean`, `regular`,
  `high` (the three ledger inequalities for `actualGrid` and `actualHeavy` at the P cost scale `ratio P`), and
  `hF : forall v a z, z ∈ tightTable -> HeaderForecast P oneKey (fun _ => v) (fun _ => a) q z R` (`strongSchedule` only): the
  hypotheses of `Draw2754P.Window.bound` as they enter `singleRow`;
* `F : Final2754P.ShortWeak P d B` (both schedules): the short and weak price data (`hd`, `S`, `W`, `hB` of `ShortWeak`) consumed
  by `short_price`, `postedShortRaw`, `weak_total`.
None of them is a P-scaled budget. Whether the candidate's ledger meets the ledger inequalities (`L`, `total`, `hd`, `mean`,
`regular`, `high`), whether `ValidAt` holds at `K = 5713`, whether `hF` holds and whether `ShortWeak P d B` holds are separate open
numeric items. The 2,754 instances are the old `Ledger2754.unscaled` (`L`), `reprice` (`total`, `hd`, `mean`, `regular`, `high`),
`Funded.valid` (`hv`) at `cap = 22451`, `heavy = 3200`, `lin = 40000`, and the old `Final2754.ShortWeak` facts at `d = 20`.
No `_5713` corollary is stated: `L`, `hv`, `mean`, `regular`, `high`, `hF` and `F` are not discharged by an existing `_5713` lemma
(`hE` and `hS` alone reduce to `meanCapEnds_5713` and `end_smaller_5713`).

Joint satisfiability: `MeanCapEnds 5713` and `EndSmaller 5713` are proved and `InScanH 5713 P` holds for `4379 <= P.K <= 5713`;
at `K = 4379` the remaining hypotheses are the outputs of `Ledger2754.unscaled`, `reprice`, `Funded.valid`, the old header
forecast and the old `ShortWeak` data.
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

def quote (q : ℕ) {Msg : Type} [DecidableEq Msg] (g : Game Answer) (a : Adv Salt Msg Answer)
    (L : ℕ) (row : Row) :=
  (sample g a q L row).law.ev (Stopped.charge g a q L row)

theorem strongSchedule (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P)
    (cap heavy lin R : ℚ) (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {aL dL : ℚ} (L : External.Ledger actualLaw largeLaw aL dL)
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
    exact singleRow P q z hE hK cap heavy lin R hv R0 L total hd mean regular high v a (hF v a z hz)
      hr large l hz h
  · refine ⟨q,Sm.w,.inr ⟨rfl, by omega⟩,?_⟩
    intro Msg _ _ v a
    have m := Final2754P.short_price P F oneKey (fun _ => v.key) q lo (by omega)
      (Strong2754P.short_mean hE P hK L oneKey (fun _ => v.key))
    unfold Sm.avg at m
    rw [RootGame.const] at m
    exact (postedShortRaw P F v a q (by omega)).trans m

theorem weakSchedule (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H)
    (hK : InScanH H P) {aL dL : ℚ} (L : External.Ledger actualLaw largeLaw aL dL)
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
    (Final2754P.weak_total P F _ (Strong2754P.clean hE P hK L) size
      (Final2754P.Interval.early_limit hS P hK _ (Strong2754P.clean hE P hK L) q lo w
        (fun b => ⟨(large b).1,(large b).2.1⟩))
      (Final2754.retry_limit lo (Wide.Scan2754P.once P h v.t hK) hn))
  by_cases b : q ≤ 2^48
  · rw [Final2754.earlyCharge,if_pos b]
    exact Wide.Scan2754P.short P _ _ _ _ _ (small b) b
  · obtain ⟨hw,_,up⟩ := large (by omega)
    exact Wide.Scan2754P.reg P _ _ _ _ _ hw (by omega) up
#print axioms strongSchedule
#print axioms weakSchedule
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
