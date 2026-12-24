import Uniform2754FinalPWindow
import Uniform2754FinalPTail
import Uniform2754FinalPInsert
import Uniform2754HeaderPTotal
/-! Helper lemmas for the mean condition of the parametric window at a scan point `P`:
the budget with its mean cap term, the pooled-cost algebra, the scaled heavy bound and the
live header bound. -/
namespace Short2755.Primary.RootGame.Alias29.External.Final2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch
open _root_.Alias29.U2754.Digest (Place)
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
open Reentry
open Final2754
open _root_.Short2755.Primary.Grid.Join.Measure

/-- The bracket inside `combine_C` of `FinalPMeanOK4`. -/
def PiM (M : ℚ) : ℚ := (1+1/10^6)*M^2/(2*(Alt131.c*2^127)*10^6)

structure WindowBudget2 (P : _root_.Alias29.U2754.DigestP.Point) (L M B : ℚ) : Prop where
  L_nn : 0 ≤ L
  M_nn : 0 ≤ M
  B_nn : 0 ≤ B
  excess : Reentry.actualGrid.sumFee (fun p => p.value
    (fun v => max 0 (Draw2754P.ratio P * v - Short2755.Primary.base))) ≤ L/10^6
  mean : Draw2754P.ratio P * Reentry.actualGrid.sumFee Load.linearFee ≤ M/10^6
  heavy : Draw2754P.ratio P * (Reentry.actualHeavy.pooledCost + 2/10^16) ≤ B/10^6
  hd : B + PiM M ≤ 3200
  total : L + headerReserveP P * 10^6 + B + PiM M ≤ 22451
  rawMean : M ≤ 40000 * Draw2754P.ratio P

theorem window_alg {r L B Pi hR : ℚ} (h1 : 1 ≤ r) (hR0 : 0 ≤ hR) (hd : B + Pi ≤ 3200)
    (tot : L + hR*10^6 + B + Pi ≤ 22451) :
    r*(L/10^6) + r^2*Pi/10^6 + r*r*(B/10^6) + hR ≤ Draw2754P.pooled 22451 3200 r := by
  unfold Draw2754P.pooled
  have h0 : (0:ℚ) ≤ r := zero_le_one.trans h1
  have a1 := mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg hR0 (by norm_num : (0:ℚ) ≤ 10^6))
  have a2 := mul_nonneg h0 (sub_nonneg.mpr tot)
  have a3 := mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg h0 (sub_nonneg.mpr h1))
  nlinarith [a1, a2, a3]

theorem heavy_scaled {I K : Type} [Fintype I] [Fintype K]
    (P : _root_.Alias29.U2754.DigestP.Point) (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows)
    (hr1 : 1 ≤ r) (ν : Law K) (m : K → Mask (Fin 512))
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P) (μ : Law I) (y : Place → I → ℚ)
    (B : ℚ) (hB : Draw2754P.ratio P * (Reentry.actualHeavy.pooledCost + 2/10^16) ≤ B/10^6)
    (large : ∀ j, μ.ev (y j) ≤ ν.ev fun k =>
      batch (Draw2754P.conditionalDraw P (m k) (carry k)) (largeLaw.readAt m k j)
        (2^40 + w.cap) (fun _ => 0) default) :
    μ.ev (sumAt (Draw2754P.liftScore y P)) ≤ r*r*(B/10^6) := by
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r), h, rfl⟩
  let old : K → _root_.Alias29.Digest.Carry := fun _ _ _ _ _ _ => 0
  have rep : largeLaw.Replay w ν m old μ y := by
    intro j
    have e : ∀ k, Draw2754P.conditionalDraw P (m k) (carry k) =
        Load.conditionalDraw (m k) (old k) :=
      fun k => Draw2754P.same_draw P (m k) (carry k) (old k)
    have hj := large j
    simp only [e] at hj
    exact hj
  have agg := largeLaw.aggregate w ν m old μ y rep
  have tot := Reentry.actualHeavy.total w r h hw ν m
  have hy : μ.ev (sumAt y) ≤ r*r*Reentry.actualHeavy.pooledCost + 2/10^16 := agg.trans tot
  have hrp := Draw2754P.ratio_pos P
  have hr0 : (0:ℚ) ≤ r := zero_le_one.trans hr1
  have hrr : (0:ℚ) ≤ r*r - 1 := by nlinarith
  rw [Draw2754P.sum_scale μ y P]
  have s1 := mul_le_mul_of_nonneg_left hy hrp.le
  have s2 : 0 ≤ (r*r - 1) * (Draw2754P.ratio P * (2/10^16)) :=
    mul_nonneg hrr (mul_nonneg hrp.le (by norm_num))
  have s3 := mul_le_mul_of_nonneg_left hB (mul_nonneg hr0 hr0)
  nlinarith [s1, s2, s3]

theorem header_live {I K : Type} [Fintype I] [Fintype K]
    (P : _root_.Alias29.U2754.DigestP.Point) (w : Row) (hw : w ∈ tightTable) (r : ℚ)
    (hr1 : 1 ≤ r) (ν : Law K) (m : K → Mask (Fin 512))
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P) (μ : Law I) (e : Place → I → ℚ)
    (hdr : ∀ j, μ.ev (e j) ≤ ν.ev fun k =>
      batch (Draw2754P.conditionalDraw P (m k) (carry k)) (Draw2754P.readHeader P (m k) j)
        (2^40+w.cap) (fun _ => 0) default) :
    μ.ev (sumAt e) ≤ r * headerReserveP P := by
  have f := Draw2754P.HeaderP.All.forecast P I K w hw ν m carry μ e hdr
  have hp : 0 ≤ headerReserveP P := by
    have := (Draw2754P.HeaderP.All.K_pos P).le
    unfold headerReserveP
    positivity
  have f' : μ.ev (sumAt e) ≤ headerReserveP P := f
  nlinarith [mul_nonneg (sub_nonneg.mpr hr1) hp]

end
end Short2755.Primary.RootGame.Alias29.External.Final2754P
