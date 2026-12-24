import Uniform2754HeaderPScale
import Uniform2754DrawPReplay
/-! Part (D) of the mean bound at a scan point `P`: the lifted, clipped mean and the
joint bound, for any trial law `μ` with an ordinary replay. The raw mean is the one of
the table law, the raw joint bound comes from `Reweighted.tape`, and both are moved to
`P` by the scale lemmas. -/
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

/-- The clipped lifted mean is nonnegative and below the lifted mean over `2^127`. -/
theorem lit_ev {I J : Type} [Fintype I] [Fintype J] (μ : Law I) (x : J → I → ℚ)
    (nn : ∀ j i, 0 ≤ x j i) (P : _root_.Alias29.U2754.DigestP.Point) :
    0 ≤ μ.ev (sumAt (Moment.lit (cutoff P) (liftScore x P))) ∧
    μ.ev (sumAt (Moment.lit (cutoff P) (liftScore x P))) ≤
      μ.ev (sumAt (liftScore x P))/2^127 := by
  have hwid : 0 < Moment.width := by norm_num [Moment.width]
  have hc : 0 ≤ 2 * cutoff P :=
    mul_nonneg (by norm_num) (mul_nonneg (ratio_pos P).le hwid.le)
  constructor
  · apply sum_nonneg
    intro i _
    exact mul_nonneg (μ.pos i) (sum_nonneg fun j _ => div_nonneg
      (le_min (mul_nonneg (ratio_pos P).le (nn j i)) hc) (by norm_num))
  · rw [←RootGame.div]
    apply RootGame.mono
    intro i
    simp only [sumAt,Moment.lit,←sum_div]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => min_le_left _ _) (by norm_num)

theorem meanOK3_D {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
    (P : _root_.Alias29.U2754.DigestP.Point) (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows)
    (ν : Law K) (m : K → Mask (Fin 512)) (t : K → _root_.Alias29.U2754.DigestP.Carry P)
    (g : Load.Grid B) (localLaw : Load.TableLaw g) (μ : Law I) (x : Place → I → ℚ)
    (nn : ∀ j i, 0 ≤ x j i) (ordinary : Draw2754P.replay P localLaw w ν m μ x t) (M : ℚ)
    (mean : Draw2754P.ratio P * g.sumFee Load.linearFee ≤ M/10^6) :
    0 ≤ μ.ev (sumAt (Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore x P))) ∧
    μ.ev (sumAt (Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore x P))) ≤
      r*M/(10^6*2^127) ∧
    pairs μ (Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore x P)) ≤
      (1+1/10^6)*(μ.ev (sumAt (Moment.lit (Draw2754P.cutoff P)
        (Draw2754P.liftScore x P))))^2 := by
  let old : K → _root_.Alias29.Digest.Carry := fun _ _ _ _ _ _ => 0
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r), h, rfl⟩
  have h1 : 1 ≤ r := by
    simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have hr : 0 ≤ r := zero_le_one.trans h1
  have l := (replay_iff P localLaw w ν m _ _ t old).mp ordinary
  have marg := localLaw.marginal w ν m μ x l
  let mix := g.mixture w ν m μ x hw marg
  have raw : μ.ev (sumAt x) ≤ r * g.sumFee Load.linearFee :=
    mix.ordinaryMean.trans (g.rescale w r h Load.linearFee Load.linearNN)
  have lifted : μ.ev (sumAt (liftScore x P)) ≤ r*M/10^6 := by
    rw [sum_scale μ x P,mul_div_assoc]
    calc ratio P * μ.ev (sumAt x) ≤ ratio P * (r * g.sumFee Load.linearFee) :=
          mul_le_mul_of_nonneg_left raw (ratio_pos P).le
      _ = r * (ratio P * g.sumFee Load.linearFee) := by ring
      _ ≤ r * (M/10^6) := mul_le_mul_of_nonneg_left mean hr
  have lit := lit_ev μ x nn P
  have jointRaw := Reweighted.tape μ ν (Moment.lit Moment.width x) w hw Census.tier
    (fun k => (m k).allowed) (fun k => (m k).weight) (g.test Load.LocalLaw.clipper) (fun k => (m k).limits)
    (fun k u => census u _ _ _ _ (m k).hx (m k).ha (m k).hb (m k).hc (m k).hd)
    (g.good _ Load.LocalLaw.pos) (fun k => (m k).law) (fun k => (m k).exactRate)
    (marg _ Load.LocalLaw.zero Load.LocalLaw.pos) (fun j l' ne => (localLaw.binary _ _ _ _ _ l j l' ne).le)
  refine ⟨lit.1, ?_, joint_scale μ x P jointRaw⟩
  calc _ ≤ μ.ev (sumAt (liftScore x P))/2^127 := lit.2
    _ ≤ (r*M/10^6)/2^127 := div_le_div_of_nonneg_right lifted (by norm_num)
    _ = r*M/(10^6*2^127) := by rw [div_div]
#print axioms meanOK3_D
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
