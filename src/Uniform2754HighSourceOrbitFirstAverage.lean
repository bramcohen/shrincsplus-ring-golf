import Uniform2754HighSourceOrbitFirstForced
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
variable {k : Fin 3} {d c : ℕ} {P : Ticket → Prop}
open Return

theorem atPinSum (k : Fin 3) (P : Ticket → Prop) (c : ℕ) :
    ∑ s, atPin k P c s = probability P := by
  unfold atPin probability
  rw [←avgSeries]
  congr 1
  funext x
  by_cases h : P x <;> simp [Masks.ind,h]

theorem averaged (h : Exposed k d P) (u : Site → Site) (hu : Function.Injective u)
    (bs : List Bool) (time : c+bs.length ≤ 46) :
    (∑ y, probability (word k P c (u y) bs)*2^bs.length) ≤ probability P * 2^(d-c) := by
  refine le_trans (sum_le_sum (fun y _ => continueBits h (u y) bs time)) ?_
  rw [←sum_mul,←sum_image hu.injOn,←atPinSum k P c]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => atPinNN _ _ _ _)

def base (d c : ℕ) : ℚ := 2^(11-(c-d))/2048
def excess (d c j : ℕ) : ℚ := 2^(j-(c-(d+11)))

theorem splitFactor (h : d≤c) (j : ℕ) :
    multiplier (d+j) c = base d c * excess d c j := by
  unfold multiplier base excess
  rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by norm_num),
    show (2048:ℚ)=2^11 by norm_num,←pow_add,←pow_add,←pow_add]
  congr 1
  omega

theorem recovered (h : d≤c) (j : ℕ) (hj : j≤11) :
    (2:ℚ)^(d+j-c) ≤ 2048 * base d c := by
  unfold base
  rw [mul_div_cancel₀ _ (by norm_num : (2048:ℚ)≠0)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms averaged
#print axioms splitFactor
#print axioms recovered
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
