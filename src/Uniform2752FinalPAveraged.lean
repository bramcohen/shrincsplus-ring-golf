import Uniform2752FinalPSchedule
import Uniform2752FinalPPostedGame
import Uniform2754FinalAveraged
/-!
Statement and proofs; built by the lead before landing.

Adapted from oldwork `Uniform2754FinalPAveraged.lean`, itself the scan-point twin of `Uniform2754FinalAveraged.lean`
(`mainCost`, `rareCost`, `Comparison`, `underAverage`). Restates, at any scan point `P : Alias29.U2754.DigestP.Point`
(scan count `P.K = 29*P.h`), the averaging step: `Comparison P ...` (main, rare, other cases) together with the ledger data of
`Uniform2752FinalPSchedule` gives `actual <= ofReal (Q * (1/2^127))`.

Kept verbatim from the old P file: the `variable` block, `mainCost`, `rareCost` (with `postedMasked P`, `Wide.Scan2754P.game`,
`Wide.Scan2754P.tries`), `Comparison`, the whole proof of `underAverage` (the `b'`, `mixed_horizon` and three-case structure).

Changes (all required by the new design):
(1) imports: `Uniform2754FinalPSchedule` -> `Uniform2752FinalPSchedule` (named hypotheses instead of `WindowBudget2`); `postedMasked P`
    still comes from the old-work module `Uniform2754FinalPPostedGame` (it only needs `Spec P` of `Uniform2754FinalPStrong`);
(2) `open Final2754P.Interval` added (for `MeanCapEnds`, `InScanH`);
(3) `Strong2754.quote` -> `Strong2754P.quote` (the point-free `quote` is now defined in `Uniform2752FinalPSchedule`; same body);
(4) the hypotheses `hK : Final2754P.InScan P` and `b : Final2754P.WindowBudget2 P Lb Mb B` of `underAverage` are replaced by the
    named hypotheses below, in the order of `strongSchedule` then `weakSchedule`; the scheduling calls become
    `strongSchedule P hE hK cap heavy lin R hv R0 L total hd mean regular high F (Q-2) hF ..` and
    `weakSchedule P hE hS hK L F (Q-2) ..`; the obtained limit is named `N` (not `L`, which is the ledger); `hF` is stated with `q := Q-2`
    and the bound type `M` (alpha-equivalent to the `Msg` of `strongSchedule`). Proof otherwise unchanged.

Constants that became functions of `P`: `Spec`, `Wide.Scan2754.Input/game/tries`, `postedMasked`, `ratio` (inside `mean`, `regular`,
`high`). Literals unchanged: `Q-2 <= 2^127`, `2^40`, `2^41`, `1/2^132`, `1/2^127`, `perAction`, `biasFactor`.

Named hypotheses, the running list (same names as `Uniform2752FinalPSchedule`), each with its 5713 status:
* `hE : MeanCapEnds H`: (b) `meanCapEnds_5713`; `hK : InScanH H P`: (b) `InScan5713` (acceptance interval, CandidateObligations items 1 and 15);
  `hS : EndSmaller H`: (b) `end_smaller_5713`; `H` is a parameter.
* `L : External.Ledger actualLaw largeLaw aL dL`: (c), the 2,754 instance is `Ledger2754.unscaled`.
* `hv : Draw2754P.Funded.ValidAt P cap heavy lin`: (c) at `K = 5713`; 2,754 instance old `Funded.valid` (`cap = 22451`, `heavy = 3200`,
  `lin = 40000`). `R0 : 0 <= R`: (a).
* `total`, `hd`, `mean`, `regular`, `high`: (c); 2,754 instance old `reprice`.
* `hF` (header forecast for every `z ∈ tightTable`): (c).
* `F : Final2754P.ShortWeak P d B`: (c); 2,754 instance the old `Final2754.ShortWeak` facts at `d = 20`.
* Not ledger data: `low`, `hi`, `hn`, `law`, `c : Comparison`, `loss`, `top` are the old hypotheses of `underAverage`, unchanged.
None of them is a P-scaled budget. Whether the candidate's ledger meets the ledger inequalities, whether `ValidAt` holds at `K = 5713`
and whether `hF` and `ShortWeak P d B` hold are separate open numeric items. No `_5713` corollary is stated (the (c) items are not
discharged by an existing `_5713` lemma).

Joint satisfiability: `MeanCapEnds 5713`, `EndSmaller 5713` are proved and `InScanH 5713 P` holds for `4379 <= P.K <= 5713`; at `K = 4379`
the remaining hypotheses are the outputs of `Ledger2754.unscaled`, `reprice`, `Funded.valid`, the old header forecast and `ShortWeak` data.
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
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754
open Final2754P.Interval
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (P : _root_.Alias29.U2754.DigestP.Point)
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)

def mainCost (k : K) (h : strong (fail k)) (L : ℕ) (w : Row) :=
  (coin k).ev fun i =>
    Strong2754P.quote (Q-2) (postedMasked P (v k i) (fail k) h).game (adv k i) L w

def rareCost (k : K) (h : usable (fail k)) (w : Row) :=
  (coin k).ev fun i =>
    Strong2754P.quote (Q-2) (Wide.Scan2754P.game P (Wide.data h) (v k i)) (adv k i) (2^40) w +
      (1-(Wide.Scan2754P.tries P h (v k i).t)^(n k i))

structure Comparison : Prop where
  main : ∀ L, Stopped.permitted (Q-2) L → ∀ w k (h : strong (fail k)),
    amount k ≤ ENNReal.ofReal (mainCost P fail coin v adv Q k h L w:ℝ) + gap k
  rare : ∀ w k, ¬strong (fail k) → ∀ h : usable (fail k),
    amount k ≤ ENNReal.ofReal (rareCost P fail coin v adv n Q k h w:ℝ) + gap k
  other : ∀ k, ¬usable (fail k) → amount k ≤ 1

theorem underAverage {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H) (hK : InScanH H P)
    (cap heavy lin R : ℚ) (hv : Draw2754P.Funded.ValidAt P cap heavy lin) (R0 : 0 ≤ R)
    {aL dL : ℚ} (L : External.Ledger actualLaw largeLaw aL dL)
    (total : aL+dL ≤ cap) (hd : dL ≤ heavy)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ aL/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ dL/10^6)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (hF : ∀ {M : Type} [Fintype M] [DecidableEq M] (v : Spec P) (a : Adv Salt M Answer) (z : Row),
      z ∈ tightTable → HeaderForecast P oneKey (fun _ => v) (fun _ => a) (Q-2) z R)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k i, n k i ≤ 2^41)
    (law : Laws keys fail) (c : Comparison P fail coin v adv n Q amount gap)
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  let p := fun k => amount k - gap k
  have b' : expectedValue keys amount ≤ expectedValue keys p +
      ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ) := by
    refine le_trans ?_ (add_le_add le_rfl loss)
    rw [←expectedValue_add]
    exact expectedValue_mono keys (fun _ => tsub_le_iff_right.mp le_rfl)
  obtain ⟨N,w,hw,m⟩ := strongSchedule P hE hK cap heavy lin R hv R0 L total hd mean regular high F (Q-2) hF
    (by omega) hi
  obtain ⟨z,r⟩ := weakSchedule P hE hS hK L F (Q-2) (by omega) hi
  apply mixed_horizon keys fail p Q low law _ _ _ actual
    (top.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b' bot_le)))
  · intro k h
    refine (tsub_le_iff_right.mpr (c.main N hw w k h)).trans
      (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
    exact (RootGame.mono (coin k)
      (fun i => m (postedMasked P (v k i) (fail k) h) (adv k i))).trans_eq
      (RootGame.const _ _)
  · intro k s h
    refine (tsub_le_iff_right.mpr (c.rare z k s h)).trans
      (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr ?_))
    exact (RootGame.mono (coin k) (fun i => r h (v k i) (adv k i) (n k i) (hn k i))).trans_eq
      (RootGame.const _ _)
  · intro k h
    exact tsub_le_self.trans (c.other k h)
#print axioms underAverage
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
