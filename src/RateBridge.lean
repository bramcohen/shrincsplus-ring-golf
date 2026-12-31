import AltSurv
import Revised
namespace Short2755.Primary.RateAudit
open Windows Coverage Credit Finset
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000
theorem taylor {y : ℚ} (lo : 0 ≤ y) (hi : y ≤ 1) :
  (l6 y : ℝ) ≤ Real.exp (-(y:ℝ)) := by
 have b := AltSurv.exp_neg_ge (y:=(y:ℝ)) (by exact_mod_cast lo) (by exact_mod_cast hi) (n:=6) (by decide)
 apply le_trans (le_of_eq ?_) b
 unfold l6
 norm_num [Finset.sum_range_succ, Nat.factorial]
structure Law (ι : Type) [Fintype ι] where
 wt : ι → ℚ
 pos : ∀ i, 0 ≤ wt i
 unit : ∑ i, wt i = 1
variable {ι : Type} [Fintype ι]
def Law.ev (μ : Law ι) (f : ι → ℚ) := ∑ i, μ.wt i * f i
theorem Law.affine (μ : Law ι) (f g : ι → ℚ) (a b : ℚ)
  (h : ∀ i, f i ≤ a+b*g i) : μ.ev f ≤ a+b*μ.ev g := by
 have z := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i))
 simp only [mul_add,sum_add_distrib,← sum_mul,μ.unit,one_mul] at z
 exact z.trans_eq (by unfold Law.ev; rw [mul_sum]; congr 1; apply sum_congr rfl; intros; ring)
structure Tape (ι : Type) [Fintype ι] extends Law ι where
 mx : ι → ℚ
 low : ∀ i, floorQ ≤ mx i
 hi : ∀ i, mx i ≤ 1
def Tape.cost (t : Tape ι) (q : ℕ) :=
 t.ev (fun i => floorQ*q+(1-(1-(t.mx i-floorQ))^q))
theorem tangent (x b : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (q : ℕ) :
  (1-b)^q+q*(1-b)^(q-1)*b ≤ (1-x)^q+q*(1-b)^(q-1)*x := by
 exact_mod_cast AltSurv.pow_tangent_one (h:=(x:ℝ)) (b:=(b:ℝ))
  (by exact_mod_cast hx) (by exact_mod_cast hx') (by exact_mod_cast hb) (by exact_mod_cast hb') q
theorem early {w : Row} (ok : OK .equal w) {q : ℕ} (lo : w.lo ≤ q) (hi : q ≤ w.hi)
  {m : ℚ} (nn : 0 ≤ m) (hm : m ≤ w.second) :
  1/2^367 + (w.theta*(q*s + q*s*(q*s)) + (1/w.theta)*m) ≤ q*early131 w := by
 have hp : 0 < (w.lo : ℚ) := by exact_mod_cast ok.1
 have hl : (w.lo : ℚ) ≤ q := by exact_mod_cast lo
 have hh : (q : ℚ) ≤ w.hi := by exact_mod_cast hi
 have ht := ok.2.2.2.2.2.2.1
 have hs : 0 ≤ s := by unfold s; positivity
 have hw := nn.trans hm
 have c : w.second/w.theta + 1/2^367 ≤ q*((w.second/w.theta + 1/2^367)/w.lo) := by
  rw [mul_div_assoc',le_div_iff₀ hp,mul_comm (w.second/w.theta + _)]
  exact mul_le_mul_of_nonneg_right hl (by positivity)
 have u := mul_le_mul_of_nonneg_left hh (show 0 ≤ w.theta*q*s^2 by positivity)
 have v := div_le_div_of_nonneg_right hm ht.le
 unfold early131
 rw [mul_add (q:ℚ)]
 rw [show (1/w.theta)*m = m/w.theta by ring]
 linarith only [c,u,v]
#print axioms early
end Short2755.Primary.RateAudit
namespace Short2755.Primary.RateAudit
open Windows Coverage Credit Finset
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
end Short2755.Primary.RateAudit
namespace Short2755.Primary.RateAudit
open Windows Coverage Credit Finset
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000
def tail (q : ℕ) (w : Row) : ℚ :=
 let v : ℚ := 1/2^w.k
 (1+s*v)^q / (1+v)^(w.cap+1)
theorem expSmall : Real.exp (-255) ≤ 1/2^367 := by
 have e : (2717 / 1000 : ℝ) ≤ Real.exp 1 := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg zero_le_one 7)
  norm_num [Finset.sum_range_succ,Nat.factorial]
 rw [Real.exp_neg,one_div]
 apply inv_anti₀ (by positivity)
 calc
  (2:ℝ)^367 ≤ (2717 / 1000 : ℝ)^255 := by norm_num
  _ ≤ (Real.exp 1)^255 := pow_le_pow_left₀ (by norm_num) e _
  _ = Real.exp 255 := by rw [← Real.exp_nat_mul]; norm_num
theorem tailBound {w : Row} (ok : OK .equal w) {q : ℕ} (hi : q ≤ w.hi) :
  tail q w ≤ 1/2^367 := by
 let v : ℚ := 1/2^w.k
 have vp : 0 ≤ v := by unfold v; positivity
 have sp : 0 ≤ s := by unfold s; positivity
 have hu : (q:ℚ)*(s*v) - (w.cap+1 : ℕ)*(v/(1+v)) ≤ -255 := by
  have ht := ok.2.2.2.2.2.2.2.1
  rw [← mul_assoc]
  exact (sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show (q:ℚ) ≤ w.hi by exact_mod_cast hi) sp) vp) le_rfl).trans ht
 have hv : 0 ≤ (v : ℝ) := by exact_mod_cast vp
 have hs : 0 ≤ (s : ℝ) := by exact_mod_cast sp
 have u1 : (1+(s:ℝ)*v)^q ≤ Real.exp (q*((s:ℝ)*v)) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp ((s:ℝ)*v)) _
 have u2 : Real.exp (((w.cap+1 : ℕ) : ℝ)*(v/(1+(v:ℝ)))) ≤ (1+(v:ℝ))^(w.cap+1) := by
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [← Real.le_log_iff_exp_le (by positivity)]
  have a := Real.one_sub_inv_le_log_of_pos (show 0 < 1+(v:ℝ) by positivity)
  exact le_trans (by field_simp; linarith) a
 suffices z : (tail q w : ℝ) ≤ (1:ℝ)/2^367 by
  exact (Rat.cast_le (K:=ℝ)).mp (by simpa using z)
 apply le_trans _ expSmall
 have hreal : (q:ℝ)*(s*v:ℚ) - ((w.cap+1:ℕ):ℝ)*(v/(1+v):ℚ) ≤ -255 := by exact_mod_cast hu
 refine le_trans ?_ (Real.exp_le_exp.mpr hreal)
 rw [Real.exp_sub]
 change (((1+s*v)^q/(1+v)^(w.cap+1):ℚ):ℝ) ≤ _
 push_cast
 exact div_le_div₀ (Real.exp_pos _).le u1 (Real.exp_pos _) (by simpa using u2)
#print axioms tailBound
end Short2755.Primary.RateAudit
