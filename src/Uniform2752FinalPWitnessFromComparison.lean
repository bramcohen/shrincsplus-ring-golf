import Uniform2752FinalPAveraged
import Uniform2752FinalPWitnessFromRow

/-!
Statement and proofs; built by the lead before landing.

Statement first. With `pay := fun k => amount k - gap k` (the `p` of `underAverage`, Uniform2752FinalPAveraged), from `c : Comparison P fail coin v adv n Q amount gap`
(variables of Uniform2752FinalPAveraged) and `hi : Q-2 <= 2^127`:
* `splitBill_eq_mainCost` : `Stopped.splitBill ν g adv q L w = ν.ev (fun j => quote q (g j) (adv j) L w)` (unfolding `splitBill`, `law`, `jointLaw.ev`, as in `singleRow`);
* `windowField_of_comparison` (hypotheses `hE : MeanCapEnds H`, `hK : InScanH H P`, `L : External.Ledger actualLaw largeLaw aL dL`): the `window` field of `WitnessPinnedS`
  with `pay := amount - gap`: for every `k` with `strong (fail k)` and `380688 <= Q-2` there are `I J p`, `amount k - gap k <= ofReal p` and a pinned window of
  `Window P Whole I J (Q-2) p`; `J := C`, `ν := coin k`, `u j := postedMasked P (v k j) (fail k) h`, `adv := adv k`, `L := 2^40` (permitted: left disjunct), the row `z` of
  the tight table covering `Q-2` as in `strongSchedule` (`tightG` when `Q-2 <= tightG.hi`, else `tightCovered` with `hi`, then `AllRows.coverage`), `p := splitBill ..`,
  the window `rowWindow` (Uniform2752FinalPWitnessFromRow) pinned by `rowWindow_pinned`, and the price link `amount k - gap k <= ofReal (mainCost ..)` from `c.main` at
  `L = 2^40` by `tsub_le_iff_right`;
* `unit_of_comparison` : `forall k, ¬usable (fail k) -> amount k - gap k <= 1` (from `c.other`, `tsub_le_self`);
* `bridge_of_top` : from `top : actual <= 1/2^132 + biasFactor * expectedValue keys amount` and `loss : expectedValue keys gap <= ofReal ((Q-2)*perAction)`, the `bridge`
  field with `pay := amount - gap` (the `b'` step of `underAverage`);
* `witnessPinnedS_of_comparison` : `WitnessPinnedS keys fail (fun k => amount k - gap k) Q actual P d` from `law`, `short`, `weak` (hypotheses), `top`, `loss`, `c`, `hi` and the
  three above.
Which fields of `Comparison` are still open inputs on main: all three. `main`, `rare` and `other` are HYPOTHESES of `underAverage` on main (Uniform2752FinalPAveraged; also the
2,754 original Uniform2754FinalAveraged): nothing on main produces them; they are the accounting that the attack's payment `amount k` is bounded by the quoted cost of the posted
game, averaged over `coin k`, plus the gap `gap k` (`main`, for strong keys, every permitted `L` and row), plus `1 - tries^n` for weak keys (`rare`), and `<= 1` otherwise (`other`).
The averaged route assumes them and discharges only what follows from them (`underAverage`: `strongSchedule`, `weakSchedule`). NOT covered here: the `weak` field of `WitnessPinnedS`
asks for a single tape `t` and bound `weakBill P h (Q-2) w t n`, while `c.rare` is an average over `i` of `quote .. + (1 - tries^n)`; so `weak` stays a hypothesis (as `short`).

Adapted from Uniform2752FinalPAveraged (`Comparison`, `mainCost`, the `b'` step), Uniform2752FinalPSchedule (`strongSchedule` row selection), Uniform2752FinalPWitnessFromRow
(`rowWindow`, `rowWindow_pinned`) and Uniform2752FinalPFixedRow (`singleRow` for the `splitBill` unfolding); new lemma statements. Joint satisfiability: not claimed; `Comparison` is an
accounting hypothesis on the producer.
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

theorem splitBill_eq_mainCost {K Msg : Type} [Fintype K] [Fintype Msg] [DecidableEq Msg]
    (ν : Law K) (g : K → Game Answer) (adv : K → Adv Salt Msg Answer) (q L : ℕ) (w : Row) :
    Stopped.splitBill ν g adv q L w = ν.ev (fun j => Strong2754P.quote q (g j) (adv j) L w) := by
  rw [Stopped.splitBill, law, jointLaw.ev]
  rfl

variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (P : _root_.Alias29.U2754.DigestP.Point)
    (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
    (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
    (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)

theorem windowField_of_comparison {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) {aL dL : ℚ}
    (Lg : External.Ledger actualLaw largeLaw aL dL)
    (c : Comparison P fail coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127) :
    ∀ k, strong (fail k) → 380688 ≤ Q-2 →
      ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (p : ℚ), amount k - gap k ≤ ENNReal.ofReal (p:ℝ) ∧
        ∃ w : Draw2754P.Window P Whole I J (Q-2) p, Pinned w := by
  intro k hk large
  obtain ⟨z,hz,l,h⟩ : ∃ z ∈ tightTable, (z.lo ≤ Q-2 ∨ z = tightG) ∧ Q-2 ≤ z.hi := by
    by_cases short : Q-2 ≤ tightG.hi
    · exact ⟨tightG,by simp [tightTable],.inr rfl,short⟩
    obtain ⟨z,hz,l,h⟩ := tightCovered (Q-2)
      ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge short).le) hi
    exact ⟨z,hz,.inl l,h⟩
  obtain ⟨r,hr⟩ := AllRows.coverage z hz
  have m := c.main (2^40) (Or.inl rfl) z k hk
  refine ⟨_, C, inferInstance, inferInstance, _, ?_,
    rowWindow P (coin k) (fun j => postedMasked P (v k j) (fail k) hk) (adv k) (Q-2) z hE hK Lg hr large l hz h,
    rowWindow_pinned P (coin k) (fun j => postedMasked P (v k j) (fail k) hk) (adv k) (Q-2) z hE hK Lg hr large l hz h⟩
  rw [splitBill_eq_mainCost]
  exact tsub_le_iff_right.mpr m

theorem unit_of_comparison (c : Comparison P fail coin v adv n Q amount gap) :
    ∀ k, ¬usable (fail k) → amount k - gap k ≤ 1 :=
  fun k h => tsub_le_self.trans (c.other k h)

theorem bridge_of_top
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys (fun k => amount k - gap k) +
        ENNReal.ofReal ((((Q-2:ℕ):ℚ)*Final2754.perAction):ℝ)) := by
  have b' : expectedValue keys amount ≤ expectedValue keys (fun k => amount k - gap k) +
      ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ) := by
    refine le_trans ?_ (add_le_add le_rfl loss)
    rw [←expectedValue_add]
    exact expectedValue_mono keys (fun _ => tsub_le_iff_right.mp le_rfl)
  exact top.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b' bot_le))

theorem witnessPinnedS_of_comparison {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) {aL dL : ℚ}
    (Lg : External.Ledger actualLaw largeLaw aL dL) {d : ℚ}
    (c : Comparison P fail coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127)
    (law : Laws keys fail)
    (short : ∀ k, strong (fail k) → Q-2 < 380688 →
      ∃ u, amount k - gap k ≤ ENNReal.ofReal (shortBill d (Q-2) u:ℝ))
    (weak : ∀ k, ¬strong (fail k) → ∀ h : usable (fail k),
      ∃ w t n, (Q-2 > 2^48 → w ∈ tightTable ∧ w.lo ≤ Q-2) ∧
        2^40+w.cap ≤ Weak.Nmax ∧ n ≤ 2^41 ∧
        amount k - gap k ≤ ENNReal.ofReal (Wide.Scan2754P.weakBill P h (Q-2) w t n:ℝ))
    (loss : expectedValue keys gap ≤ ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))
    (top : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue keys amount) :
    WitnessPinnedS keys fail (fun k => amount k - gap k) Q actual P d :=
  ⟨law, short, windowField_of_comparison P fail coin v adv n Q amount gap hE hK Lg c hi, weak,
    unit_of_comparison P fail coin v adv n Q amount gap c, bridge_of_top (keys := keys) (actual := actual) (Q := Q) (amount := amount) (gap := gap) loss top⟩

#print axioms splitBill_eq_mainCost
#print axioms windowField_of_comparison
#print axioms unit_of_comparison
#print axioms bridge_of_top
#print axioms witnessPinnedS_of_comparison
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
