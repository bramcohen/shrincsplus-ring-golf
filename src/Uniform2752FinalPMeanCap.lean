import Uniform2752FinalPInterval
import Uniform2754HeaderLedger
import Uniform2754DrawPScale
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open Final2754
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Uniform2754.Calls.DigestP (acceptance)
structure MeanCapEnds (H : ℕ) : Prop where
 row : ∀ (w : Row) (r : ℚ), (w,r) ∈ AllRows.rows →
  (r*40000/10^6 + 1/10^6)/2^127 + (r*r*3200/10^6/2^127 + Cap.F w) ≤
   (Alt131.acc/2)*(1/2/(((H:ℚ)/4379)*a0*2^127))
theorem meanCapEnds_5713 : MeanCapEnds 5713 :=
 ⟨fun w r h => by
   simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
   rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel⟩
theorem acc_base_pos (P : _root_.Alias29.U2754.DigestP.Point) : 0 < Alt131.acc := by
 have h := _root_.Short2755.Primary.RootGame.Alias29.Draw2754P.full_mass P
 have hr := _root_.Short2755.Primary.RootGame.Alias29.Draw2754P.ratio_pos P
 have hp := acc_pos P
 rw [h] at hp
 by_contra hn
 push_neg at hn
 nlinarith [mul_nonneg hr.le (neg_nonneg.mpr hn)]
theorem tighterMeanCapP {H : ℕ} (E : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
  (hK : InScanH H P)
  (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
  (r*40000/10^6 + 1/10^6)/2^127 + (r*r*3200/10^6/2^127 + Cap.F w) ≤
   (Alt131.acc/2)*(1/2/scaled P) := by
 have hs := scaled_pos P
 have h1 : scaled P ≤ ((H:ℚ)/4379) * a0 * 2^127 := by
  unfold scaled
  exact mul_le_mul_of_nonneg_right (acc_le P hK) (by positivity)
 have h2 : 1/2/(((H:ℚ)/4379)*a0*2^127) ≤ 1/2/scaled P := by
  gcongr
 have ha : 0 ≤ Alt131.acc/2 := (div_pos (acc_base_pos P) (by norm_num)).le
 exact (E.row w r h).trans (mul_le_mul_of_nonneg_left h2 ha)
#print axioms meanCapEnds_5713
#print axioms tighterMeanCapP
end
end Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
