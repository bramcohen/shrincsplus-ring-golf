import Uniform2752FinalPFixedRow
import Uniform2752FinalPWitnessPinned

/-!
Statement and proofs; built by the lead before landing.

Statement first. The index types do depend on `k`: in `fixedRow` the window is `Draw2754P.Window P Whole Ix K q p` with `Ix = Space G adv q (2^40) w`
(depends on the spec law `ν`, the specs `u`, the adversaries `adv`, `q` and the row `w`) and `J = K` the key type of the sub-key law `ν`; these are chosen per
outer key `k`. The `window` field of `WitnessPinned` quantifies `I J` once for all `k` (they are structure parameters), so it cannot be produced from per-key
data. Proposed sigma form, below: `WitnessPinnedS`, the same structure with the window field `∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) p, ...` per key,
and `witnessedPinnedS`, `witnessedPinned` with `hF` quantified over all `I J`. (`hF` for all `I J` is the same checked statement, since it only mentions the window.)

* `rowWindow` : the box of `fixedRow` as a definition (hypotheses `hE hK L`, `ν u adv q w`, `h : (w,r) ∈ AllRows.rows`, `low`, `edge`, `hw`, `hi` as in `fixedRow`):
  `Draw2754P.Window P Whole (Space G adv q (2^40) w) K q (Stopped.splitBill ν G adv q (2^40) w)`.
* `rowWindow_pinned : Pinned (rowWindow ..)` by `⟨rfl, rfl⟩` (the fields `g := actualGrid`, `c := actualHeavy`).
* `windowField_of_rows` : from per-key data (a finite sub-key type `J`, message type `Msg`, law `ν`, specs `u`, adversaries `adv`, a row `(w,r) ∈ AllRows.rows`
  with `edge`, `hw`, `hi`, and the named PRICE LINK `pay k <= Stopped.splitRisk ν G adv (Q-2)`, the posted risk of Alias29ColumnStopped 39-41)
  for every `k` with `strong (fail k)` and `380688 <= Q-2`, produce the window field of `WitnessPinnedS`, with `p := splitBill ν G adv (Q-2) (2^40) w` and
  `pay k <= ofReal p` from the link and `Stopped.split_le` (`permitted`: `L = 2^40`).
The price link stays a hypothesis, inside the per-key data. Where `pay` is fixed is not decided here: it enters only through the link.

Adapted from Uniform2752FinalPFixedRow (`fixedRow` 83-97: the box) and Uniform2752FinalPWitnessPinned (`WitnessPinned`, `witnessedPinned`);
changes: the box is a definition, `I J` become per-key existentials, `hF` is quantified over all `I J`.
Hypotheses and status: `hE` (b), `hK` (b), `L` (c: the ledger of `fixedRow`), per-key data (c: the producer's obligations), as in `fixedRow`.
Joint satisfiability: `rowWindow` exists whenever `fixedRow`'s hypotheses hold; nothing is claimed that they do.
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

section row
variable (P : _root_.Alias29.U2754.DigestP.Point)
variable {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (u : K → Spec P) (adv : K → Adv Salt Msg Answer) (q : ℕ) (w : Row)
local notation "G" => (fun k => Spec.game (u k))
local notation "M" => (fun k => Spec.m (u k))
local notation "T" => (fun k => Wide.Scan2754P.Input.t (Spec.toInput (u k)))
local notation "Ix" => Space G adv q (2^40) w
local notation "Tr" => trial ν G adv q (2^40) w

def rowWindow {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) {a d : ℚ}
    (L : External.Ledger actualLaw largeLaw a d) {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    Draw2754P.Window P Whole Ix K q (Stopped.splitBill ν G adv q (2^40) w) :=
  ⟨Tr,w,r,h,edge,ordinary P u adv q w actualLaw,
      fun j i => positive (u i.1) actualLaw.score lowPos j (path P u adv q w i),
      ν,M,actualGrid,actualLaw,actualHeavy,largeLaw,T,ordinary_replay P ν u adv q w actualLaw,
      _root_.Short2755.Primary.RootGame.Alias29.External.Strong2754P.high P u adv q w largeLaw,high_replay P ν u adv q w largeLaw,
      headers P u adv q w,headers_ev P ν u adv q w,point P ν u adv q w,
      early hE P hK L ν u adv q w h low edge hw hi,Stopped.split_trial ν G adv q (2^40) w⟩

theorem rowWindow_pinned {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) {a d : ℚ}
    (L : External.Ledger actualLaw largeLaw a d) {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG) (hw : w ∈ tightTable) (hi : q ≤ w.hi) :
    Pinned (rowWindow P ν u adv q w hE hK L h low edge hw hi) :=
  ⟨rfl, rfl⟩
end row

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

structure WitnessPinnedS (P : _root_.Alias29.U2754.DigestP.Point) (d : ℚ) : Prop where
  law : Laws keys fail
  short : ∀ k, strong (fail k) → Q-2 < 380688 →
    ∃ u, pay k ≤ ENNReal.ofReal (shortBill d (Q-2) u:ℝ)
  window : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (p : ℚ), pay k ≤ ENNReal.ofReal (p:ℝ) ∧
      ∃ w : Draw2754P.Window P Whole I J (Q-2) p, Pinned w
  weak : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
    ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
      2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
      pay k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill P h (Q-2) w t n:ℝ)
  unit : ∀ k, ¬usable (fail k) → pay k ≤ 1
  bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))

theorem windowField_of_rows (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H)
    (hK : InScanH H P) {a d : ℚ} (L : External.Ledger actualLaw largeLaw a d)
    (data : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
      ∃ (J : Type) (_ : Fintype J) (Msg : Type) (_ : Fintype Msg) (_ : DecidableEq Msg)
        (ν : Law J) (u : J → Spec P) (adv : J → Adv Salt Msg Answer) (w : Row) (r : ℚ),
        (w,r) ∈ AllRows.rows ∧ (w.lo ≤ Q-2 ∨ w = tightG) ∧ w ∈ tightTable ∧ Q-2 ≤ w.hi ∧
        pay k ≤ Stopped.splitRisk ν (fun j => Spec.game (u j)) adv (Q-2)) :
    ∀ k, strong (fail k) → 380688 ≤ Q-2 →
      ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (p : ℚ), pay k ≤ ENNReal.ofReal (p:ℝ) ∧
        ∃ w : Draw2754P.Window P Whole I J (Q-2) p, Pinned w := by
  intro k hk large
  obtain ⟨J, iJ, Msg, iM, dM, ν, u, adv, w, r, h, edge, hw, hi, hpay⟩ := data k hk large
  exact ⟨_, J, inferInstance, iJ, _,
    hpay.trans (Stopped.split_le ν (fun j => Spec.game (u j)) adv (Q-2) (2^40) w (Or.inl rfl)),
    rowWindow P ν u adv (Q-2) w hE hK L h large edge hw hi,
    rowWindow_pinned P ν u adv (Q-2) w hE hK L h large edge hw hi⟩

theorem witnessedPinnedS (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H)
    (hK : InScanH H P) {aL dL : ℚ} (L : External.Ledger actualLaw largeLaw aL dL)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (cap heavy lin R : ℚ) (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ a/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {I J : Type} [Fintype I] [Fintype J] {p : ℚ} (u : Draw2754P.Window P Whole I J (Q-2) p),
      380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (u.m k) (u.carry k)) (Draw2754P.readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : WitnessPinnedS keys fail pay Q actual P d) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply Final2754.mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨I,J,iI,iJ,p,hp,w,hw⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (Draw2754P.Window.bound P cap heavy lin R hv R0 w large total hd
          (by rw [hw.1]; exact mean) (by rw [hw.1]; exact regular) (by rw [hw.2]; exact high) (hF w large))))
    · obtain ⟨u,hu⟩ := e.short k hk (by omega)
      have m := Final2754P.short_price P F oneKey (fun _ => u) (Q-2) (by omega) (by omega)
        (short_mean hE P hK L oneKey (fun _ => u))
      unfold Sm.avg at m
      rw [RootGame.const] at m
      exact hu.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr m))
  · intro k hk h
    obtain ⟨w,t,n,hw,size,hn,paid⟩ := e.weak k hk h
    have b : WeakCase P (Q-2) (pay k) :=
      ⟨Wide.data h, clean hE P hK L, w, hw, size, _, Wide.Scan2754P.once P h t hK, n, hn, paid⟩
    exact WeakCase.bound P hS hK F b (by omega)

#print axioms rowWindow
#print axioms rowWindow_pinned
#print axioms windowField_of_rows
#print axioms witnessedPinnedS
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
