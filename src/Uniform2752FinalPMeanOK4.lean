import Uniform2754FinalPMeanOK3
import Uniform2754FinalPMeanOK2
import Uniform2754FinalPMeanOK
import Uniform2752FinalPInterval
set_option autoImplicit false
/-! Clipped lifted mean at a scan point `P` in the interval: the cap `Alt131.c` stays below
twice the lifted window cutoff, the pointwise premise of `meanok_pointwise` for the clipped
lifted scores, and the combination of the off-diagonal identity with the joint bound. -/
namespace Short2755.Primary.RootGame.Alias29.Draw2752P
open Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.DigestP ShrincsGolfCandidate.CodeW
noncomputable section
variable {S : _root_.Short2755.Primary.RootGame.Alias29.External.Final2752P.ScanSheet}
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

/-- The window referee's condition `2 * width >= C`, about the cap only. -/
theorem c_le_width : Alt131.c * 2^127 ≤ 2 * (78/100 : ℚ) := by
  first
    | decide +kernel
    | norm_num [Alt131.c, Alt131.A]

theorem c_pos : 0 < Alt131.c := by
  unfold Alt131.c
  exact div_pos (Nat.cast_pos.mpr (by positivity))
    (Nat.cast_pos.mpr (by norm_num [Alt131.A]))

theorem cut_cap (P : _root_.Alias29.U2754.DigestP.Point) (hK : External.Final2752P.InScan S P) :
    Alt131.c ≤ 2 * Draw2754P.cutoff P / 2^127 := by
  have hk : Alt131.K_MSG ≤ P.K := le_trans S.ratio_lo hK.lo
  have hk' : (Alt131.K_MSG : ℚ) ≤ P.K := by exact_mod_cast hk
  have h1 : 1 ≤ ratio P := by
    unfold ratio
    rw [le_div_iff₀ (by norm_num)]
    linarith [Draw2754P.kmsg]
  have hw : Moment.width = 78/100 := by norm_num [Moment.width]
  have h2 : Alt131.c ≤ 2 * (78/100 : ℚ) / 2^127 := by
    rw [le_div_iff₀ (by norm_num)]
    exact c_le_width
  refine h2.trans ?_
  unfold cutoff
  rw [hw]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  nlinarith

theorem hV_ok {I : Type} (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : External.Final2752P.InScan S P) (x : Place → I → ℚ) (i : I) (j : Place) :
    min Alt131.c (Draw2754P.liftScore x P j i / 2^127) ≤
      Moment.lit (Draw2754P.cutoff P) (Draw2754P.liftScore x P) j i := by
  have hc := cut_cap P hK
  unfold Moment.lit Moment.cut
  rcases le_total (Draw2754P.liftScore x P j i) (2 * Draw2754P.cutoff P) with h | h
  · rw [min_eq_left h]
    exact min_le_right _ _
  · rw [min_eq_right h]
    exact (min_le_left _ _).trans hc

theorem combine_C {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
    (P : _root_.Alias29.U2754.DigestP.Point) (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows)
    (ν : Law K) (m : K → Mask (Fin 512)) (t : K → _root_.Alias29.U2754.DigestP.Carry P)
    (g : Load.Grid B) (localLaw : Load.TableLaw g) (μ : Law I) (x : Place → I → ℚ)
    (nn : ∀ j i, 0 ≤ x j i) (ordinary : Draw2754P.replay P localLaw w ν m μ x t) (M : ℚ)
    (mean : Draw2754P.ratio P * g.sumFee Load.linearFee ≤ M/10^6) :
    μ.ev (fun i => ((sumAt (Moment.lit (cutoff P) (liftScore x P)) i)^2 -
        ∑ j, ((Moment.lit (cutoff P) (liftScore x P)) j i)^2) / (2*Alt131.c)) ≤
      r^2 * ((1+1/10^6) * M^2 / (2*(Alt131.c*2^127)*10^6)) / (10^6*2^127) := by
  obtain ⟨h0, h1, h2⟩ := meanOK3_D P w r h ν m t g localLaw μ x nn ordinary M mean
  have hc : 0 < Alt131.c := c_pos
  have hc' : Alt131.c ≠ 0 := hc.ne'
  have hdiv : μ.ev (fun i => ((sumAt (Moment.lit (cutoff P) (liftScore x P)) i)^2 -
        ∑ j, ((Moment.lit (cutoff P) (liftScore x P)) j i)^2) / (2*Alt131.c)) =
      μ.ev (fun i => (sumAt (Moment.lit (cutoff P) (liftScore x P)) i)^2 -
        ∑ j, ((Moment.lit (cutoff P) (liftScore x P)) j i)^2) / (2*Alt131.c) :=
    RootGame.div μ _ _
  rw [hdiv, External.Final2754P.offdiag μ (Moment.lit (cutoff P) (liftScore x P))]
  have hsq := pow_le_pow_left₀ h0 h1 2
  have h3 : pairs μ (Moment.lit (cutoff P) (liftScore x P)) ≤
      (1+1/10^6) * (r*M/(10^6*2^127))^2 := by
    have h4 := h2.trans (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℚ) ≤ 1+1/10^6))
    exact h4
  calc pairs μ (Moment.lit (cutoff P) (liftScore x P)) / (2*Alt131.c)
      ≤ ((1+1/10^6) * (r*M/(10^6*2^127))^2) / (2*Alt131.c) :=
        div_le_div_of_nonneg_right h3 (by positivity)
    _ = r^2 * ((1+1/10^6) * M^2 / (2*(Alt131.c*2^127)*10^6)) / (10^6*2^127) := by
        field_simp
#print axioms combine_C
end
end Short2755.Primary.RootGame.Alias29.Draw2752P