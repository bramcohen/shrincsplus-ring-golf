import Alias29HeaderExp
import Alias29HeaderWitness
namespace Alias29.Header.Price
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
section
theorem scale (q b : ℕ) : g q b = lateCap (weight q) b := by
  unfold g lateCap
  simp only [sum_range_succ,sum_range_zero]
  rfl

theorem means (q b : ℕ) : m q b = 66*b*weight q 6 +
    ∑ k ∈ range 5, weight q (7+k)*(b*2^(k+7)) := by
  unfold m
  simp only [sum_range_succ,sum_range_zero]
  change b * (66*weight q 6 + 2^7*weight q 7 + 2^8*weight q 8 + 2^9*weight q 9 +
    2^10*weight q 10 + 2^11*weight q 11) = _
  ring

def supplement (q b t : ℕ) : ℕ :=
    expU q t (g q b)*extra q b t + expU q t (lim q b)*fringe q b t

theorem budget {q b u t : ℕ} (hq : 0 < weight q 6) (hu : u ∣ R) (hu' : 0 < u) :
    (((u-1:ℕ):ℝ)/u) + ((expU q t (lim q b):ℝ)/R-1) *
      (m q b:ℝ) / (2048*(lim q b:ℝ)) + (supplement q b t:ℝ)/(2048*R^2)
      ≤ (B q u b t:ℝ)/R := by
  have hl : 0 < lim q b := by unfold lim; omega
  have hR : (0:ℝ) < R := by unfold R; positivity
  have hr : 0 < R := by decide
  let l := expU q t (lim q b)
  have h0 : R ≤ l := by
    have h := le_trans (one_le_pow₀ (ge q t)) (exp_upper hq t (lim q b))
    rw [le_div_iff₀ hR,one_mul] at h
    exact_mod_cast h
  have e0 := Nat.div_mul_cancel (dvd_mul_of_dvd_right hu (u-1))
  have e : ((((u-1)*R/u:ℕ):ℝ)/R) = (((u-1:ℕ):ℝ)/u) := by
    rw [div_eq_div_iff hR.ne' (by positivity)]
    exact_mod_cast e0
  have z := ceilReal (x:=(l-R)*m q b) (y:=2048*lim q b) (by omega)
  have v := ceilReal (x:=supplement q b t) (y:=2048*R) (by omega)
  simp only [Nat.cast_mul,Nat.cast_sub h0,Nat.cast_ofNat] at z v
  unfold B
  simp only [Nat.cast_add,add_div]
  rw [e]
  apply add_le_add (add_le_add le_rfl ?_) ?_
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right z hR.le)
    unfold l
    field_simp
  · refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right v hR.le)
    ring

theorem exponential_extra {q : ℕ} (hq : 0 < weight q 6) (t v : ℕ) :
    (base q t)^v - 1 ≤ ((expU q t v-R:ℕ):ℝ)/R := by
  have hr : (0:ℝ) < R := by unfold R; positivity
  have he := exp_upper hq t v
  have h := le_trans (one_le_pow₀ (ge q t)) he
  rw [le_div_iff₀ hr,one_mul] at h
  rw [Nat.cast_sub (show R ≤ expU q t v by exact_mod_cast h),sub_div,div_self hr.ne']
  linarith
end

theorem four : ∀ q : Fin 79, ∀ k : Fin 3,
    4*weight q 6 ≤ weight q (k.val+1) := by decide +kernel

def extraAt (q b t k : ℕ) :=
  (b*2^k-1)*(expU q t (2*weight q (k+1))-R)
def fringeAt (q t k : ℕ) := 2*(expU q t (weight q (k+1))-R)
def lastAt (q b t k : ℕ) := b*2^k*(expU q t (2*weight q (k+1))-R)
def prem (q b t k : ℕ) :=
  if k < 3 then expU q t (g q b)*extraAt q b t k + expU q t (lim q b)*fringeAt q t k
  else expU q t (lim q b)*lastAt q b t k

attribute [local irreducible] expU

private theorem fourSum (a b : ℕ) (e f h : ℕ → ℕ) :
    (∑ k ∈ range 5, if k < 3 then a*e k + b*f k else b*h k) =
    a*(0+e 0+e 1+e 2) + b*(h 4+h 3+f 0+f 1+f 2) := by
  simp only [sum_range_succ,sum_range_zero]
  norm_num
  ring

theorem total_prem (q b t : ℕ) : (∑ k ∈ range 5, prem q b t k) = supplement q b t := by
  have h := fourSum (expU q t (g q b)) (expU q t (lim q b)) (extraAt q b t)
    (fringeAt q t) (lastAt q b t)
  refine h.trans ?_
  have fold3 (x : ℕ) (f : ℕ → ℕ) :
      x+f 0+f 1+f 2 = (List.range 3).foldl (fun a k => a + f k) x := by rfl
  unfold supplement
  apply congrArg₂ Nat.add
  · exact congrArg (Nat.mul _) (fold3 0 (extraAt q b t))
  · apply congrArg (Nat.mul _)
    refine (fold3 (lastAt q b t 4+lastAt q b t 3) (fringeAt q t)).trans ?_
    unfold fringe
    apply congrArg (fun x => (List.range 3).foldl (fun a k => a + fringeAt q t k) x)
    apply congrArg₂ Nat.add
    · exact congrArg₂ Nat.mul (congrArg (Nat.mul b) (show 2^4=16 by decide))
        (congrArg (fun k => expU q t (2*weight q k)-R) (show 4+1=5 by decide))
    · exact congrArg₂ Nat.mul (congrArg (Nat.mul b) (show 2^3=8 by decide))
        (congrArg (fun k => expU q t (2*weight q k)-R) (show 3+1=4 by decide))

def ip (x : ℝ) (q b k : ℕ) :=
  x^(if k < 3 then g q b else lim q b) * (x^(2*weight q (k+1))-1)
def fp (x : ℝ) (q b k : ℕ) :=
  x^(lim q b) * (x^(weight q (k+1))-1)

theorem premium {q k : ℕ} (hq : q ≤ 78) (_hk : k < 5) {x : ℝ} (hx : 1 ≤ x) (b : ℕ) :
    2*fp x q b k ≤ ip x q b k := by
  have h0 : 0 ≤ x := by linarith
  have h1 : 1 ≤ x^(weight q (k+1)) := one_le_pow₀ hx
  have e : x^(2*weight q (k+1))-1 = (x^(weight q (k+1))+1)*(x^(weight q (k+1))-1) := by
    rw [Nat.mul_comm,pow_mul]; ring
  unfold ip fp
  rw [e,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  split
  · rename_i h
    have he := pow_le_pow_right₀ hx (show 4*weight q 6 ≤ weight q (k+1)
      from four ⟨q,by omega⟩ ⟨k,h⟩)
    rw [show 4*weight q 6=2*weight q 6*2 by omega,pow_mul] at he
    rw [lim,pow_add,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg (x^(2*weight q 6)-1)]
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem simple_charge {q t : ℕ} (hq : q ≤ 78) (u v : ℕ) :
    base q t^u * (base q t^v-1) ≤
      (↑(expU q t u * (expU q t v-R)):ℝ)/((R:ℝ)^2) := by
  have h : 0 < weight q 6 := positive ⟨q,by omega⟩ ⟨6,by decide⟩
  have hr : (0:ℝ)<R := by unfold R; positivity
  refine (mul_le_mul (exp_upper h t u) (exponential_extra h t v)
    (sub_nonneg.mpr (one_le_pow₀ (ge q t))) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul,div_mul_div_comm,sq]

private theorem loose {i f : ℝ} {x r a : ℕ} (he : 2*f ≤ i)
    (hr : a ≤ r) (hl : r ≤ x) :
    ((x-r:ℕ):ℝ)*i + (↑(2*r):ℝ)*f ≤ ((x-a:ℕ):ℝ)*i + (↑(2*a):ℝ)*f := by
  rw [Nat.cast_sub hl,Nat.cast_sub (hr.trans hl),Nat.cast_mul,Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr hr))
  norm_num
  linarith

theorem charge_rate {q t b k r : ℕ} (hq : q ≤ 78) (hk : k < 5) (hr : 1 ≤ r)
    (hb : r ≤ b*2^k) :
    ((b*2^k-r:ℕ):ℝ)*ip (base q t) q b k + (↑(2*r):ℝ)*fp (base q t) q b k ≤
      (prem q b t k:ℝ)/(R:ℝ)^2 := by
  have he := premium hq hk (ge q t) b
  by_cases h : k < 3
  · refine (loose he hr hb).trans ?_
    unfold ip fp prem extraAt fringeAt
    rw [if_pos h,if_pos h]
    have u := simple_charge (t:=t) hq (g q b) (2*weight q (k+1))
    have v := simple_charge (t:=t) hq (lim q b) (weight q (k+1))
    refine (add_le_add (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) (b*2^k-1)))
      (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) (2*1)))).trans_eq ?_
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring
  · refine (loose he (Nat.zero_le _) hb).trans ?_
    unfold ip prem lastAt
    rw [if_neg h,if_neg h,Nat.sub_zero,Nat.mul_zero,Nat.cast_zero,zero_mul,add_zero]
    have u := simple_charge (t:=t) hq (lim q b) (2*weight q (k+1))
    refine (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans_eq ?_
    simp only [Nat.cast_mul]
    ring
end
end Alias29.Header.Price
