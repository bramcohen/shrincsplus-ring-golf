import Uniform2752FinalPWitness
/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPWitness.lean` (on main; `shortBill`, `Witness`, `witnessed`); changes: the window grid index type is fixed to
`Whole` (`Alias29ContactsGrid`), the window field of the witness carries a `Pinned` window (`u.g = actualGrid` and `u.c = actualHeavy`), and
`mean`, `regular`, `high` are stated once over `actualGrid` / `actualHeavy` (as `Uniform2752FinalPFixedRow` lines 83-85) instead of for every window.
Namespace `Strong2754P`; `shortBill`, `Witness`, `witnessed` are not restated.

* `Pinned u` : `u.g = actualGrid ∧ u.c = actualHeavy`, for `u : Draw2754P.Window P Whole I J q p`. The other window fields (`localLaw`, `big`,
  `trial`, `row`, ...) stay free.
* `WitnessPinned P d I J` : the fields of `Witness` (`law`, `short`, `weak`, `unit`, `bridge` unchanged); `window` yields, for
  `380688 <= Q-2`, `p` with `pay k <= ofReal p` and a window `w : Window P Whole I J (Q-2) p` with `Pinned w`.
* `witnessedPinned`: `actual <= ENNReal.ofReal (Q*(1/2^127))` for `3 <= Q`. Proof of `witnessed`, with `Window.bound` applied to the pinned
  window; the pin rewrites `w.g` to `actualGrid` (`hw.1`) and `w.c` to `actualHeavy` (`hw.2`) in the three ledger hypotheses.

The pin is the point. In `witnessed` the hypotheses `mean`, `regular`, `high` are required for every window, while `g`, `localLaw`, `c`, `big` are free
fields of `Window`. Raising `c.f t j` for `29 <= j <= 98` keeps `Charges` and `HighLaw` valid and makes `pooledCost` unbounded, so `high for every window`
is unsatisfiable, and the statement with it would be vacuous. `Pinned` fixes only `g` and `c`, the only fields those three hypotheses mention.
`Pinned` is an obligation on the producer of a `WitnessPinned`: the producer must show that the attack yields a window at the actual data
(`g = actualGrid`, `c = actualHeavy`). It is not proved here. `hF` is still stated for every window (it mentions `trial`, `ν`, `m`, `carry`, `row`);
that is a separate open check and is not changed here.

Constants that became functions of `P` and literals that stay: as in `witnessed` (`380688`, `2^40`, `2^41`, `2^48`, `1/2^132`, `1/2^127`, ... stay).

Named hypotheses and 5713 status:
(a) none new;
(b) `hE : MeanCapEnds H` (`meanCapEnds_5713`), `hS : EndSmaller H` (`end_smaller_5713`), `hK : InScanH H P` (acceptance interval, CandidateObligations
    items 1 and 15; `InScan5713`);
(c) open numeric items: `L`, `F : ShortWeak P d B`, `hv`, `total`, `hd`, `mean`, `regular`, `high` (now over the actual data), `hF`.
No `_5713` corollary is stated: the (c) items are not discharged by existing `_5713` lemmas.

Joint satisfiability: the (c) hypotheses are the ledger and forecast checks of the fixed row (`Uniform2752FinalPFixedRow`) at `actualGrid`, `actualHeavy`;
a pinned window exists at `G = Whole` as built in `fixedRow` (`g := actualGrid`, `c := actualHeavy`), so the `window` field is not vacuous provided the producer pins.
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

def Pinned {P : _root_.Alias29.U2754.DigestP.Point} {I J : Type} [Fintype I] [Fintype J] {q : ℕ} {p : ℚ}
    (u : Draw2754P.Window P Whole I J q p) : Prop :=
  u.g = actualGrid ∧ u.c = actualHeavy

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

structure WitnessPinned (P : _root_.Alias29.U2754.DigestP.Point) (d : ℚ) (I J : Type)
    [Fintype I] [Fintype J] : Prop where
  law : Laws keys fail
  short : ∀ k, strong (fail k) → Q-2 < 380688 →
    ∃ u, pay k ≤ ENNReal.ofReal (shortBill d (Q-2) u:ℝ)
  window : ∀ k, strong (fail k) → 380688 ≤ Q-2 →
    ∃ p : ℚ, pay k ≤ ENNReal.ofReal (p:ℝ) ∧ ∃ w : Draw2754P.Window P Whole I J (Q-2) p, Pinned w
  weak : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
    ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
      2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
      pay k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill P h (Q-2) w t n:ℝ)
  unit : ∀ k, ¬usable (fail k) → pay k ≤ 1
  bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys pay + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ))

theorem witnessedPinned (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H)
    (hK : InScanH H P) {aL dL : ℚ} (L : External.Ledger actualLaw largeLaw aL dL)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (cap heavy lin R : ℚ) (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    {I J : Type} [Fintype I] [Fintype J]
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ a/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {p : ℚ} (u : Draw2754P.Window P Whole I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (u.m k) (u.carry k)) (Draw2754P.readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : WitnessPinned keys fail pay Q actual P d I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply Final2754.mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨p,hp,w,hw⟩ := e.window k hk large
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

#print axioms witnessedPinned
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
