import Uniform2752ColumnsCellData
import Uniform2752ColumnsTargets
/-!
# The 99 `TBounds` from the Product cells, given the root comparison

Statement first.
* `Reentry.CellDataV.tbounds`: for any `CellDataV k i`, `meanRoot ≤ m`, `∑ⱼ wⱼ · Phi a b Lⱼ 2 ≤ h` and
  `feeRoot ≤ f` give `ScalarCell.TBounds k i m h f` (from `hfeeAt` at `0`, `W/4 = (1/2)²·W`,
  `W = (1/2)⁰·W`, with `CellDataV.lane` and `root_fee_env`).
* `Columns.readout_<k>_<i>` (from 33 exact kernel checks including nonzero lanes): the three readouts of the Product cell at its checked
  page are at most `tgt33 k i`.
* `Columns.tbounds_of_rootCostV`: the 99 `TBounds` statements `hT` of `security_2752_targets`, from the
  NAMED INPUT `rc : ∀ k i, chosen k i → RootCostV k i` (Columns §3, root comparison against the
  checked page, on main in `Uniform2752ColumnsCellData`).
* `Strong2754P.security_2752_rootCostV`: `security_2752_targets` with `hT` replaced by `rc`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
open scoped Classical
noncomputable section

variable {k : Fin 3} {i : Fin 28}

theorem CellDataV.tbounds (d : CellDataV k i) {m h f : ℚ}
    (hm : d.meanRoot ≤ m) (hh : (∑ j, d.w j * Phi d.a d.b (d.L j) 2) ≤ h) (hf : d.feeRoot ≤ f) :
    ScalarCell.TBounds k i m h f := by
  have hc : 0 ≤ Load.unitCap k := Load.capPos k
  have hW := ScalarCell.width_pos
  have key : ∀ (θ : ℚ) (g : d.ι → ℚ), 0 ≤ θ →
      (∀ j, fee1 (d.ν j) (d.Z j) θ ≤ Load.unitCap k * g j) →
      rd k i (ordFeeAt θ) ≤ Load.unitCap k * ∑ j, d.w j * g j := by
    intro θ g hθ hg
    refine (d.hfeeAt θ hθ).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc d.w j * fee1 (d.ν j) (d.Z j) θ ≤ d.w j * (Load.unitCap k * g j) :=
          mul_le_mul_of_nonneg_left (hg j) (d.hw0 j)
      _ = Load.unitCap k * (d.w j * g j) := by ring
  refine ⟨?_, ?_, ?_⟩
  · refine (key 0 (fun j => d.L j 0) le_rfl fun j => ?_).trans (mul_le_mul_of_nonneg_left hm hc)
    have l := d.lane j 0 (by norm_num)
    rwa [Th_zero] at l
  · have e : Moment.width / 4 = ((1:ℚ)/2)^2 * Moment.width := by ring
    rw [e]
    exact (key _ (fun j => Phi d.a d.b (d.L j) 2) (by positivity) fun j =>
      root_fee_env (d.ν j) (d.Z j) (d.hZ j) (d.L j) (Load.unitCap k) d.a d.b d.t16
        d.ha d.hb d.hab d.ht d.hwid (d.lane j) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left hh hc)
  · have e : Moment.width = ((1:ℚ)/2)^0 * Moment.width := by ring
    rw [e]
    exact (key _ (fun j => Phi d.a d.b (d.L j) 0) (by positivity) fun j =>
      root_fee_env (d.ν j) (d.Z j) (d.hZ j) (d.L j) (Load.unitCap k) d.a d.b d.t16
        d.ha d.hb d.hab d.ht d.hwid (d.lane j) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left hf hc)

end
end Short2755.Primary.RootGame.Alias29.Reentry

namespace Uniform2754.ChainDetailed.Product.Columns
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.Targets (tgt33)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The three readouts of the Product cell `(k, i)` at its checked page, against `tgt k`:
`∑ⱼ wⱼ Lⱼ 0 ≤ m`, `∑ⱼ wⱼ Phi a b Lⱼ 2 ≤ H₂`, `∑ⱼ wⱼ Phi a b Lⱼ 0 ≤ f`. -/
def Readout (k : Fin 3) (i : Fin 28) (t : ℚ × ℚ × ℚ) : Prop :=
  (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j * productL k i j 0) ≤ t.1 ∧
  (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j *
      Reentry.Phi (CellCommon.aOf k) (CellCommon.bOf k) (productL k i j) 2) ≤ t.2.1 ∧
  (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j *
      Reentry.Phi (CellCommon.aOf k) (CellCommon.bOf k) (productL k i j) 0) ≤ t.2.2

def ExactReadout (k : Fin 3) (i : Fin 28) : Prop :=
  (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j *
      productL k i j 0) = (tgt33 k i).1 ∧
  (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j *
      Reentry.Phi (CellCommon.aOf k) (CellCommon.bOf k) (productL k i j) 2) =
        (tgt33 k i).2.1 ∧
  (∑ j : Fin (i.val + 1), CellCommon.wRoot (Event.width k) (i.val + 1) j *
      Reentry.Phi (CellCommon.aOf k) (CellCommon.bOf k) (productL k i j) 0) =
        (tgt33 k i).2.2 ∧
  productL k i ⟨0, Nat.zero_lt_succ _⟩ 0 ≠ 0

theorem ExactReadout.bound {k : Fin 3} {i : Fin 28} (h : ExactReadout k i) :
    Readout k i (tgt33 k i) :=
  ⟨le_of_eq h.1, le_of_eq h.2.1, le_of_eq h.2.2.1⟩

private abbrev E (k : Fin 3) (i : Fin 28) := ExactReadout k i
private abbrev R (k : Fin 3) (i : Fin 28) := Readout k i (tgt33 k i)
private theorem re {k : Fin 3} {i : Fin 28} (h : ExactReadout k i := by unfold ExactReadout; decide +kernel) : E k i := h

theorem readoutEq_0_8 : E 0 8 := re
theorem readout_0_8 : R 0 8 := ExactReadout.bound readoutEq_0_8

theorem readoutEq_0_9 : E 0 9 := re
theorem readout_0_9 : R 0 9 := ExactReadout.bound readoutEq_0_9

theorem readoutEq_0_10 : E 0 10 := re
theorem readout_0_10 : R 0 10 := ExactReadout.bound readoutEq_0_10

theorem readoutEq_0_11 : E 0 11 := re
theorem readout_0_11 : R 0 11 := ExactReadout.bound readoutEq_0_11

theorem readoutEq_0_12 : E 0 12 := re
theorem readout_0_12 : R 0 12 := ExactReadout.bound readoutEq_0_12

theorem readoutEq_0_13 : E 0 13 := re
theorem readout_0_13 : R 0 13 := ExactReadout.bound readoutEq_0_13

theorem readoutEq_0_14 : E 0 14 := re
theorem readout_0_14 : R 0 14 := ExactReadout.bound readoutEq_0_14

theorem readoutEq_0_15 : E 0 15 := re
theorem readout_0_15 : R 0 15 := ExactReadout.bound readoutEq_0_15

theorem readoutEq_0_16 : E 0 16 := re
theorem readout_0_16 : R 0 16 := ExactReadout.bound readoutEq_0_16

theorem readoutEq_0_17 : E 0 17 := re
theorem readout_0_17 : R 0 17 := ExactReadout.bound readoutEq_0_17

theorem readoutEq_0_18 : E 0 18 := re
theorem readout_0_18 : R 0 18 := ExactReadout.bound readoutEq_0_18

theorem readoutEq_0_19 : E 0 19 := re
theorem readout_0_19 : R 0 19 := ExactReadout.bound readoutEq_0_19

theorem readoutEq_0_20 : E 0 20 := re
theorem readout_0_20 : R 0 20 := ExactReadout.bound readoutEq_0_20

theorem readoutEq_0_21 : E 0 21 := re
theorem readout_0_21 : R 0 21 := ExactReadout.bound readoutEq_0_21

theorem readoutEq_0_22 : E 0 22 := re
theorem readout_0_22 : R 0 22 := ExactReadout.bound readoutEq_0_22

theorem readoutEq_0_23 : E 0 23 := re
theorem readout_0_23 : R 0 23 := ExactReadout.bound readoutEq_0_23

theorem readoutEq_0_24 : E 0 24 := re
theorem readout_0_24 : R 0 24 := ExactReadout.bound readoutEq_0_24

theorem readoutEq_0_25 : E 0 25 := re
theorem readout_0_25 : R 0 25 := ExactReadout.bound readoutEq_0_25

theorem readoutEq_0_26 : E 0 26 := re
theorem readout_0_26 : R 0 26 := ExactReadout.bound readoutEq_0_26

theorem readoutEq_1_11 : E 1 11 := re
theorem readout_1_11 : R 1 11 := ExactReadout.bound readoutEq_1_11

theorem readoutEq_1_12 : E 1 12 := re
theorem readout_1_12 : R 1 12 := ExactReadout.bound readoutEq_1_12

theorem readoutEq_1_13 : E 1 13 := re
theorem readout_1_13 : R 1 13 := ExactReadout.bound readoutEq_1_13

theorem readoutEq_1_14 : E 1 14 := re
theorem readout_1_14 : R 1 14 := ExactReadout.bound readoutEq_1_14

theorem readoutEq_1_15 : E 1 15 := re
theorem readout_1_15 : R 1 15 := ExactReadout.bound readoutEq_1_15

theorem readoutEq_1_16 : E 1 16 := re
theorem readout_1_16 : R 1 16 := ExactReadout.bound readoutEq_1_16

theorem readoutEq_1_17 : E 1 17 := re
theorem readout_1_17 : R 1 17 := ExactReadout.bound readoutEq_1_17

theorem readoutEq_1_18 : E 1 18 := re
theorem readout_1_18 : R 1 18 := ExactReadout.bound readoutEq_1_18

theorem readoutEq_1_19 : E 1 19 := re
theorem readout_1_19 : R 1 19 := ExactReadout.bound readoutEq_1_19

theorem readoutEq_1_20 : E 1 20 := re
theorem readout_1_20 : R 1 20 := ExactReadout.bound readoutEq_1_20

theorem readoutEq_1_21 : E 1 21 := re
theorem readout_1_21 : R 1 21 := ExactReadout.bound readoutEq_1_21

theorem readoutEq_1_22 : E 1 22 := re
theorem readout_1_22 : R 1 22 := ExactReadout.bound readoutEq_1_22

theorem readoutEq_1_23 : E 1 23 := re
theorem readout_1_23 : R 1 23 := ExactReadout.bound readoutEq_1_23

theorem readoutEq_1_24 : E 1 24 := re
theorem readout_1_24 : R 1 24 := ExactReadout.bound readoutEq_1_24

theorem readout (k : Fin 3) (i : Fin 28) (h : chosen k i) : Readout k i (tgt33 k i) := by
  rcases k with ⟨kv, hk⟩
  rcases i with ⟨iv, hi⟩
  unfold chosen at h
  simp only at h
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · interval_cases iv
    · exact readout_0_8
    · exact readout_0_9
    · exact readout_0_10
    · exact readout_0_11
    · exact readout_0_12
    · exact readout_0_13
    · exact readout_0_14
    · exact readout_0_15
    · exact readout_0_16
    · exact readout_0_17
    · exact readout_0_18
    · exact readout_0_19
    · exact readout_0_20
    · exact readout_0_21
    · exact readout_0_22
    · exact readout_0_23
    · exact readout_0_24
    · exact readout_0_25
    · exact readout_0_26
  · interval_cases iv
    · exact readout_1_11
    · exact readout_1_12
    · exact readout_1_13
    · exact readout_1_14
    · exact readout_1_15
    · exact readout_1_16
    · exact readout_1_17
    · exact readout_1_18
    · exact readout_1_19
    · exact readout_1_20
    · exact readout_1_21
    · exact readout_1_22
    · exact readout_1_23
    · exact readout_1_24

/-- **The 99 `TBounds` from the Product cells.** Named input: `rc`, Columns §3's root comparison
against the checked page on each of the 33 chosen cells. -/
theorem tbounds_of_rootCostV (rc : ∀ k i, chosen k i → RootCostV k i) :
    ∀ k i, chosen k i →
      Reentry.ScalarCell.TBounds k i (tgt33 k i).1 (tgt33 k i).2.1 (tgt33 k i).2.2 := fun k i h =>
  have r := readout k i h
  (productCellDataVV2 k i (chosen_not_aligned h) (rc k i h)).tbounds r.1 r.2.1 r.2.2

end
end Uniform2754.ChainDetailed.Product.Columns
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
open Draw2754P.FundedOffPoint

variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752)
    (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer)
    (Q : ℕ) (amount : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)

/-- **The 2,752 security statement from the Product cells.** `security_2752_targets` with the 99
`TBounds` proved from the cells (`Columns.tbounds_of_rootCostV`). Hypotheses: the local image
arguments (`Ut Us Ub Uo`, `ft fs fb fo`), the reader (`coin v adv amount`, `cmp` at n = gap = 0,
`top` in the form (6), `low`, `hi`), the root comparison `rc` (Columns §3) on the 33 chosen cells, `hM1` and `hH1`. -/
theorem security_2752_rootCostV
    (ft : ∀ ρ sk t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut ρ sk) t x 3)
    (fs : ∀ ρ sk s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub ρ sk) b x 1)
    (fo : ∀ ρ sk p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo ρ sk) p x)
    (rc : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i →
      _root_.Uniform2754.ChainDetailed.Product.Columns.RootCostV k i)
    (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (cmp : Comparison point2752
      (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo))
      coin v adv (fun _ _ => 0) Q amount (fun _ => 0))
    (top : actual ≤ ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  security_2752_targets Ut Us Ub Uo coin v adv Q amount actual ft fs fb fo
    (_root_.Uniform2754.ChainDetailed.Product.Columns.tbounds_of_rootCostV rc) hM1 hH1 low hi cmp top

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
