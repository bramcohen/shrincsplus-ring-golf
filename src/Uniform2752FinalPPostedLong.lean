import Uniform2752FinalPRowTape
import Uniform2752FinalPEarly
import Uniform2752FinalPWindow
import Alias29ColumnStopped
import Tight

/-! Statement and proofs; built by the lead before landing.

Parametric twins, for a scan point `P : Alias29.U2754.DigestP.Point` (`P.K = 29*P.h`), of `postedBoundRow` and `postedLongGame`
(`Uniform2754FinalPostedLong.lean`, `postedBoundRow` from line 27, `postedLongGame` from line 41). Both conclude
`Stopped.splitRisk ν G adv q <= ENNReal.ofReal (allowanceAt q : ℝ)` with `G = fun k => Spec.game (u k)`. The proofs are the old ones;
the box is `Draw2754P.Window P Whole I K q (Stopped.splitBill ν G adv q (2^40) w)` of `Uniform2752FinalPWindow`, filled with
`R := trial ν G adv q (2^40) w`, `x := ordinary P ..`, `y := high P ..`, `e := headers P ..`, `carry := T`, and the fields
`g := actualGrid`, `localLaw := actualLaw`, `c := actualHeavy`, `big := largeLaw`.

Renames: `Spec` -> `Spec P`; `Draw2754.Window` -> `Draw2754P.Window P Whole`; `ordinary_replay`, `high_replay`, `headers_ev`, `point`, `path`,
`positive` -> the `P` versions of `Uniform2752FinalPRowTape` / `Uniform2754FinalPReplay` / `Uniform2754FinalPLocal`; `early` -> `early` of
`Uniform2752FinalPEarly`; `Window.bound` -> `Draw2754P.Window.bound`; `Wide.Scan2754.Input` -> `Wide.Scan2754P.Input`.
The old hypotheses `fit : Fits room` and `ok : 0 <= room + Draw2754.gain` are replaced by the named hypotheses below, listed as
hypotheses (no `LedgerData` structure: it would not shorten the statements, since each theorem is used with the same list once).
Deviation from a pure rename: in `postedLongGame` the header forecast `hF` is quantified over every row `z ∈ tightTable`, because the row is
chosen inside the proof (old file had no such hypothesis, `Fits` was row independent).

Constants that became functions of `P`: `Spec`, `ratio` (inside `mean`, `regular`, `high`), `conditionalDraw`, `readHeader`, `Carry`,
`liftScore`. Literals that are not functions of `K` and stay as in the old file: `380688`, `761376`, `2^40`, `2^127`, `2^40+w.cap`,
`10^6`, `2/10^16`, the row tables `tightTable`, `tightG`, and the reference point `4379` inside `MeanCapEnds`; `cap`, `heavy`, `lin`
(old `22451`, `3200`, `40000`) are parameters.

Named hypotheses:
* `hE : MeanCapEnds H` and `hK : InScanH H P`, the acceptance interval (CandidateObligations items 1 and 15); `H` is a parameter.
* `L : External.Ledger actualLaw largeLaw a d`, the ledger data consumed by `early` (`Uniform2752FinalPEarly`).
* `hv : Funded.ValidAt P cap heavy lin`, `Rv0 : 0 <= Rv`, `total : a + d <= cap`, `hd : d <= heavy`, `mean`, `regular`, `high`,
  `hF`: the hypotheses of `Draw2754P.Window.bound` (`Uniform2752FinalPWindow`), same names.
None of them is a P-scaled budget (no 22400 claim at any `K`). Whether the candidate's ledger meets the inequalities `L`, `total`, `hd`,
`mean`, `regular`, `high`, and whether `ValidAt P cap heavy lin` holds at `K = 5713`, are separate open numeric items. The 2,754
instances are `Ledger2754.unscaled` (`Uniform2754FinalReserve.lean:8`) for `L`, `reprice` (`Uniform2754HeaderLedger.lean:16`) for
`total`, `hd`, `mean`, `regular`, `high`, and the old `Funded.valid` (`Uniform2754HeaderValid.lean:17`) for `hv` with `cap = 22451`,
`heavy = 3200`, `lin = 40000`.
The `K = 5713` instances are `postedBoundRow_5713`, `postedLongGame_5713`: they take `hK : InScan5713 P` and discharge `hE` by `meanCapEnds_5713`.
Joint satisfiability: at `K = 4379` (`H = 5713`, `InScanH 5713 P` holds) the ledger hypotheses are the outputs of `Ledger2754.unscaled` and
`reprice`, `hv` is `Funded.valid`, and `hE` is `meanCapEnds_5713`. -/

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
variable (P : _root_.Alias29.U2754.DigestP.Point)
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Wide.Scan2754P.Input.t (Spec.toInput (u k)))
local notation "I" => Space G adv q (2^40) w
local notation "R" => trial ν G adv q (2^40) w
local notation "X" => ordinary P u adv q w actualLaw
local notation "Y" => high P u adv q w largeLaw
local notation "E" => headers P u adv q w

theorem postedBoundRow {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P)
    {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d) (cap heavy lin Rv : ℚ)
    (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (Rv0 : 0 ≤ Rv)
    (total : a+d ≤ cap) (hd : d ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + Rv ≤ a/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ d/10^6)
    (hF : ∀ y' : Place → (I) → ℚ, (∀ j, (R).tape.ev (y' j) ≤ ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (M k) (T k)) (Draw2754P.readHeader P (M k) j)
          (2^40+w.cap) (fun _ => 0) default) → (R).tape.ev (sumAt y') ≤ Rv)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    Stopped.splitRisk ν G adv q ≤ ENNReal.ofReal (allowanceAt q:ℝ) := by
  let box : Draw2754P.Window P Whole I K q (Stopped.splitBill ν G adv q (2^40) w) :=
    ⟨R,w,r,h,edge,X,
      fun j i => positive (u i.1) actualLaw.score lowPos j (path P u adv q w i),
      ν,M,actualGrid,actualLaw,actualHeavy,largeLaw,T,ordinary_replay P ν u adv q w actualLaw,
      Y,high_replay P ν u adv q w largeLaw,
      E,headers_ev P ν u adv q w,point P ν u adv q w,
      early hE P hK L ν u adv q w h low edge hw hi,Stopped.split_trial ν G adv q (2^40) w⟩
  exact (Stopped.split_le ν G adv q (2^40) w (.inl rfl)).trans
    (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
      (box.bound P cap heavy lin Rv hv Rv0 low total hd mean regular high hF)))

theorem postedLongGame {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P)
    {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d) (cap heavy lin Rv : ℚ)
    (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (Rv0 : 0 ≤ Rv)
    (total : a+d ≤ cap) (hd : d ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + Rv ≤ a/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ d/10^6)
    (hF : ∀ z : Row, z ∈ tightTable →
      ∀ y' : Place → Space (fun k => Spec.game (u k)) adv q (2^40) z → ℚ,
      (∀ j, (trial ν (fun k => Spec.game (u k)) adv q (2^40) z).tape.ev (y' j) ≤ ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (Spec.m (u k)) (Wide.Scan2754P.Input.t (Spec.toInput (u k))))
          (Draw2754P.readHeader P (Spec.m (u k)) j)
          (2^40+z.cap) (fun _ => 0) default) →
      (trial ν (fun k => Spec.game (u k)) adv q (2^40) z).tape.ev (sumAt y') ≤ Rv)
    (large : 380688 ≤ q) (hi : q ≤ 2^127) :
    Stopped.splitRisk ν (fun k => Spec.game (u k)) adv q ≤ ENNReal.ofReal (allowanceAt q:ℝ) := by
  obtain ⟨z,hz,l,h⟩ : ∃ z ∈ tightTable, (z.lo ≤ q ∨ z = tightG) ∧ q ≤ z.hi := by
    by_cases short : q ≤ tightG.hi
    · exact ⟨tightG,by simp [tightTable],.inr rfl,short⟩
    obtain ⟨z,hz,l,h⟩ := tightCovered q
      ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge short).le) hi
    exact ⟨z,hz,.inl l,h⟩
  obtain ⟨r,hr⟩ := AllRows.coverage z hz
  exact postedBoundRow P ν u adv q z hE hK L cap heavy lin Rv hv Rv0 total hd mean regular high
    (hF z hz) hr large l hz h

/-- The `K = 5713` instance of `postedBoundRow`. -/
theorem postedBoundRow_5713 (hK : InScan5713 P)
    {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d) (cap heavy lin Rv : ℚ)
    (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (Rv0 : 0 ≤ Rv)
    (total : a+d ≤ cap) (hd : d ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + Rv ≤ a/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ d/10^6)
    (hF : ∀ y' : Place → (I) → ℚ, (∀ j, (R).tape.ev (y' j) ≤ ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (M k) (T k)) (Draw2754P.readHeader P (M k) j)
          (2^40+w.cap) (fun _ => 0) default) → (R).tape.ev (sumAt y') ≤ Rv)
    {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    Stopped.splitRisk ν G adv q ≤ ENNReal.ofReal (allowanceAt q:ℝ) :=
  postedBoundRow P ν u adv q w meanCapEnds_5713 hK L cap heavy lin Rv hv Rv0 total hd mean regular high
    hF h low edge hw hi

/-- The `K = 5713` instance of `postedLongGame`. -/
theorem postedLongGame_5713 (hK : InScan5713 P)
    {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d) (cap heavy lin Rv : ℚ)
    (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (Rv0 : 0 ≤ Rv)
    (total : a+d ≤ cap) (hd : d ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + Rv ≤ a/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ d/10^6)
    (hF : ∀ z : Row, z ∈ tightTable →
      ∀ y' : Place → Space (fun k => Spec.game (u k)) adv q (2^40) z → ℚ,
      (∀ j, (trial ν (fun k => Spec.game (u k)) adv q (2^40) z).tape.ev (y' j) ≤ ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (Spec.m (u k)) (Wide.Scan2754P.Input.t (Spec.toInput (u k))))
          (Draw2754P.readHeader P (Spec.m (u k)) j)
          (2^40+z.cap) (fun _ => 0) default) →
      (trial ν (fun k => Spec.game (u k)) adv q (2^40) z).tape.ev (sumAt y') ≤ Rv)
    (large : 380688 ≤ q) (hi : q ≤ 2^127) :
    Stopped.splitRisk ν (fun k => Spec.game (u k)) adv q ≤ ENNReal.ofReal (allowanceAt q:ℝ) :=
  postedLongGame P ν u adv q meanCapEnds_5713 hK L cap heavy lin Rv hv Rv0 total hd mean regular high hF large hi

#print axioms postedBoundRow
#print axioms postedLongGame
#print axioms postedBoundRow_5713
#print axioms postedLongGame_5713
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
