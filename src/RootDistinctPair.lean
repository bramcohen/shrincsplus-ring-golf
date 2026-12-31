import RootGamePositions
import RootDecode
import ByOwner
import RootGate
import Mathlib
import RootJoint
import RootIntegrationDecode
import RootPrefixGeometry
import High
namespace Short2755.Primary.RootGame.Distinct
open Windows RateAudit Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
noncomputable section
def gam : ℚ := 1+1/10^9
def amp : ℚ := 1+57/10^9
def single (p : ℚ) (f : ℕ → ℚ) : ℕ → ℕ → ℚ
 | 0,i => f i
 | n+1,i => (1-p)*single p f n i + p*single p f n (i+1)
def joint (p q : ℚ) (f g : ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
 | 0,i,j => f i*g j
 | n+1,i,j => (1-p-q)*joint p q f g n i j +
   p*joint p q f g n (i+1) j + q*joint p q f g n i (j+1)
structure Safe (p : ℚ) : Prop where
 lo : 0 ≤ p
 hi : p ≤ 1/2
 oth : 1 ≤ gam*(1-p)
structure Good (f : ℕ → ℚ) : Prop where
 nn : ∀ i, 0 ≤ f i
 cut : ∀ i, 28 < i → f i = 0
variable {p q : ℚ} {f g : ℕ → ℚ}
theorem pos (hp : Safe p) (hf : Good f) (n i : ℕ) : 0 ≤ single p f n i := by
 induction n generalizing i with
 | zero => exact hf.nn i
 | succ n ih => exact add_nonneg (mul_nonneg (by linarith [hp.hi]) (ih i)) (mul_nonneg hp.lo (ih _))
theorem step (hp : Safe p) (hq : Safe q) (x y u v : ℚ)
  (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
  (1-p-q)*(x*y)+p/gam*(u*y)+q/gam*(x*v) ≤
   ((1-p)*x+p*u)*((1-q)*y+q*v) := by
 have tg : 0 < gam := by decide +kernel
 have a : p/gam ≤ p*(1-q) := by
  rw [div_le_iff₀ tg]
  linarith only [mul_le_mul_of_nonneg_left hq.oth hp.lo]
 have b : q/gam ≤ q*(1-p) := by
  rw [div_le_iff₀ tg]
  linarith only [mul_le_mul_of_nonneg_left hp.oth hq.lo]
 linarith only [mul_le_mul_of_nonneg_right a (mul_nonneg hu hy),
  mul_le_mul_of_nonneg_right b (mul_nonneg hx hv),
  mul_nonneg (mul_nonneg hp.lo hq.lo) (mul_nonneg hx hy),
  mul_nonneg (mul_nonneg hp.lo hq.lo) (mul_nonneg hu hv)]
theorem both (hp : Safe p) (hq : Safe q) (hf : Good f) (hg : Good g)
  (n i j : ℕ) :
  gam^(i+j)*joint p q f g n i j ≤ amp*(single p f n i*single q g n j) := by
 have ta : 0 ≤ amp := by decide +kernel
 have tg : 0 < gam := by decide +kernel
 induction n generalizing i j with
 | zero =>
   simp only [joint,single]
   by_cases h : i+j ≤ 56
   · exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀
      (by decide +kernel : 1 ≤ gam) h).trans (by decide +kernel)) (mul_nonneg (hf.nn i) (hg.nn j))
   by_cases a : 28 < i
   · simp [hf.cut i a]
   simp [hg.cut j (by omega)]
 | succ n ih =>
   have a := mul_le_mul_of_nonneg_left (ih i j) (by linarith only [hp.hi,hq.hi] : 0 ≤ 1-p-q)
   have b := mul_le_mul_of_nonneg_left (ih (i+1) j) (div_nonneg hp.lo tg.le)
   have c := mul_le_mul_of_nonneg_left (ih i (j+1)) (div_nonneg hq.lo tg.le)
   rw [show i+1+j = i+j+1 by omega,pow_succ] at b
   rw [←Nat.add_assoc,pow_succ] at c
   have d := mul_le_mul_of_nonneg_left (step hp hq _ _ _ _
    (pos hp hf n i) (pos hq hg n j) (pos hp hf n (i+1)) (pos hq hg n (j+1))) ta
   rw [single,single,joint]
   refine le_trans ?_ d
   refine le_trans ?_ ((add_le_add (add_le_add a b) c).trans_eq (by ring))
   exact le_of_eq (by field_simp)
theorem pair (hp : Safe p) (hq : Safe q) (hf : Good f) (hg : Good g) (n : ℕ) :
  joint p q f g n 0 0 ≤ amp*(single p f n 0*single q g n 0) := by
 simpa using both hp hq hf hg n 0 0
#print axioms pair
end
end Short2755.Primary.RootGame.Distinct
