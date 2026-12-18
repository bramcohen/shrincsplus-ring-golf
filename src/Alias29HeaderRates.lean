import Alias29HeaderMoment
namespace Alias29.Header.Price
open Finset
noncomputable section
set_option maxHeartbeats 1000000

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
