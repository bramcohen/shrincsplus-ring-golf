import RootGate
import Mathlib
import RootJoint
import RootDecode
import ByOwner
import RootIntegrationDecode
import RootPrefixGeometry
import High
namespace Short2755.Primary.RootGame
open Windows Credit Coverage RateAudit Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 10000
variable {I : Type} [Fintype I]
theorem mono (μ : Law I) {f g : I → ℚ} (h : ∀ i, f i ≤ g i) :
 μ.ev f ≤ μ.ev g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i)
theorem add (μ : Law I) (f g : I → ℚ) :
  μ.ev (fun i => f i + g i) = μ.ev f + μ.ev g := by
 simp only [Law.ev,mul_add,sum_add_distrib]
theorem sub (μ : Law I) (f g : I → ℚ) :
  μ.ev (fun i => f i - g i) = μ.ev f - μ.ev g := by
 simp only [Law.ev,mul_sub,sum_sub_distrib]
theorem const (μ : Law I) (a : ℚ) : μ.ev (fun _ => a) = a := by
 rw [Law.ev,←sum_mul,μ.unit,one_mul]
theorem mul (μ : Law I) (a : ℚ) (f : I → ℚ) :
  μ.ev (fun i => a * f i) = a * μ.ev f := by
 unfold Law.ev
 rw [mul_sum]
 exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
theorem div (μ : Law I) (f : I → ℚ) (a : ℚ) :
  μ.ev (fun i => f i / a) = μ.ev f / a := by
 simp only [Law.ev,mul_div_assoc',sum_div]
def variance (μ : Law I) (x : I → ℚ) := μ.ev (fun i => (x i - μ.ev x)^2)
theorem centered (μ : Law I) (x : I → ℚ) (s : ℚ) :
  μ.ev (fun i => (x i - μ.ev x + s)^2) = variance μ x + s^2 := by
 have h : (fun i => (x i - μ.ev x + s)^2) =
   (fun i => (x i - μ.ev x)^2 + (2*s)*(x i - μ.ev x) + s^2) := by
  funext i; ring
 rw [h,add,add,mul,sub,const,const]
 unfold variance
 ring
theorem point {x u c d : ℚ} (hu : 0 ≤ u) (hd : 0 < d) :
  max c x ≤ c + (x+u-c+d)^2/(4*d) := by
 apply max_le
 · exact le_add_of_nonneg_right (by positivity)
 · rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
   nlinarith only [sq_nonneg (x+u-c-d),mul_nonneg hu hd.le]
theorem majorize (μ : Law I) (mx x y : I → ℚ) (c d m : ℚ)
  (hd : 0 < d) (hm : μ.ev x ≤ m) (h : ∀ i, mx i ≤ max c (x i) + y i) :
  μ.ev mx ≤ c + (variance μ x + (m-c+d)^2)/(4*d) + μ.ev y := by
 have est (i : I) : mx i ≤ c + (x i - μ.ev x + (m-c+d))^2/(4*d) + y i := by
  apply (h i).trans
  apply add_le_add _ le_rfl
  rw [show x i - μ.ev x + (m-c+d) = x i + (m-μ.ev x)-c+d by ring]
  exact point (sub_nonneg.mpr hm) hd
 apply (mono μ est).trans
 rw [add,add,const,div,centered]
end
end Short2755.Primary.RootGame
