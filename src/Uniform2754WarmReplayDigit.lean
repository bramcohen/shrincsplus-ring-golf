import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset

namespace Uniform2754.WarmReplayDigit

/-- A bound on one specified coefficient and the contribution below it.
The higher coefficients are arbitrary, so the encoded integer may be reduced
modulo any power above this position. -/
def At (B : ℤ) (t : ℕ) (x a m : ℤ) : Prop :=
  |a| ≤ m ∧ ∃ k : ℤ, |x - (a+B*k)*B^t| * B ≤ m*B^t

variable {B x a m y b n : ℤ} {t : ℕ}

theorem zero (B : ℤ) (t : ℕ) : At B t 0 0 0 :=
  ⟨by simp,0,by simp⟩

theorem At.add (p : At B t x a m) (q : At B t y b n) (h : 0 ≤ B) :
    At B t (x+y) (a+b) (m+n) := by
  obtain ⟨ha,k,hk⟩ := p
  obtain ⟨hb,l,hl⟩ := q
  refine ⟨(abs_add_le _ _).trans (add_le_add ha hb),k+l,?_⟩
  rw [show x+y-(a+b+B*(k+l))*B^t = (x-(a+B*k)*B^t)+(y-(b+B*l)*B^t) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_add_le _ _) h)
  rw [add_mul,add_mul m n]
  exact add_le_add hk hl

theorem At.widen (p : At B t x a m) (h : 0 ≤ B) (hm : m ≤ n) :
    At B t x a n := by
  obtain ⟨ha,k,hk⟩ := p
  exact ⟨ha.trans hm,k,hk.trans (mul_le_mul_of_nonneg_right hm (pow_nonneg h t))⟩

theorem monomial (hB : 1 ≤ B) (x : ℤ) (e t : ℕ) :
    At B t (x*B^e) (if e=t then x else 0) |x| := by
  have h : 0 ≤ B := by omega
  rcases lt_trichotomy e t with he|rfl|he
  · rw [if_neg he.ne]
    refine ⟨by simp,0,?_⟩
    simp only [mul_zero,add_zero,zero_mul,sub_zero,abs_mul,abs_of_nonneg (pow_nonneg h e)]
    rw [mul_assoc,←pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB he) (abs_nonneg _)
  · rw [if_pos rfl]
    exact ⟨le_rfl,0,by simpa using mul_nonneg (abs_nonneg x) (pow_nonneg h e)⟩
  · rw [if_neg he.ne']
    refine ⟨by simp,x*B^(e-(t+1)),?_⟩
    have eq : x*B^e = (0+B*(x*B^(e-(t+1))))*B^t := by
      calc
        _ = x*(B^(e-(t+1))*B^(t+1)) := by rw [←pow_add,Nat.sub_add_cancel he]
        _ = _ := by rw [pow_succ]; ring
    rw [eq,sub_self,abs_zero,zero_mul]
    exact mul_nonneg (abs_nonneg _) (pow_nonneg h _)

theorem At.sum {ι : Type} (s : Finset ι) (X A M : ι → ℤ) (hB : 0 ≤ B)
    (p : ∀ i ∈ s, At B t (X i) (A i) (M i)) :
    At B t (∑ i ∈ s, X i) (∑ i ∈ s, A i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero B t
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (p i (mem_insert_self _ _)).add
      (ih fun j hj => p j (mem_insert_of_mem hj)) hB

theorem At.scale (p : At B t x a m) (s : ℤ) :
    At B t (s*x) (s*a) (|s| * m) := by
  obtain ⟨ha,k,hk⟩ := p
  refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _),s*k,?_⟩
  rw [show s*x-(s*a+B*(s*k))*B^t = s*(x-(a+B*k)*B^t) by ring,abs_mul,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

theorem At.unique (p : At B t x a m) (q : At B t x b n) (hB : m+n < B) : a=b := by
  obtain ⟨ha,k,hk⟩ := p
  obtain ⟨hb,l,hl⟩ := q
  have h : 0 < B := by have := abs_nonneg a; have := abs_nonneg b; omega
  have hp := pow_pos h t
  have e : |(a+B*k)-(b+B*l)| * B < B := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [mul_right_comm,←abs_of_pos hp,←abs_mul]
    rw [show ((a+B*k)-(b+B*l))*B^t = (x-(b+B*l)*B^t) - (x-(a+B*k)*B^t) by ring]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_sub _ _) h.le)
    rw [add_mul,abs_of_pos hp]
    apply lt_of_le_of_lt (add_le_add hl hk)
    rw [←add_mul,add_comm n]
    exact mul_lt_mul_of_pos_right hB hp
  have z : (a+B*k)-(b+B*l) = 0 := by
    by_contra ne
    have he : 1 ≤ |(a+B*k)-(b+B*l)| := by
      have := abs_pos.mpr ne
      omega
    exact (not_le.mpr e) (by simpa using mul_le_mul_of_nonneg_right he h.le)
  have u : |a-b| < B := lt_of_le_of_lt ((abs_sub a b).trans (add_le_add ha hb)) hB
  have v : a-b=B*(l-k) := by rw [mul_sub]; omega
  rw [v,abs_mul,abs_of_pos h] at u
  by_contra ne
  have t' : l-k ≠ 0 := by intro hn; rw [hn,mul_zero] at v; omega
  have ht : 1 ≤ |l-k| := by have := abs_pos.mpr t'; omega
  exact (not_le.mpr u) (by simpa using mul_le_mul_of_nonneg_left ht h.le)

/-- Removing a multiple of a higher place leaves the selected coefficient unchanged. -/
theorem At.reduce (p : At B t x a m) {r : ℕ} (hr : t < r) :
    At B t (x % B^r) a m := by
  obtain ⟨ha,k,hk⟩ := p
  refine ⟨ha,k-B^(r-(t+1))*(x/B^r),?_⟩
  have hz : B^r = B^(r-(t+1))*B^t*B := by
    rw [mul_assoc,←pow_succ,←pow_add]
    congr 1
    omega
  rw [Int.emod_def]
  have he : x - B^r * (x / B^r) - (a+B*(k-B^(r-(t+1))*(x/B^r)))*B^t =
      x - (a+B*k)*B^t := by
    generalize x / B^r = w
    rw [hz]
    ring
  rw [he]
  exact hk

/-- Two packed coordinates can contribute at the central offset only
when their indices agree and their series degrees sum to the target. -/
theorem collision (i j f g h : ℕ) (hi : i ≤ 28) (hj : j ≤ 28) :
    i+29*f+(28-j+29*g) = 28+29*h ↔ i=j ∧ f+g=h := by omega

theorem product (hB : 1 ≤ B) (x y : ℤ) (i j f g h : ℕ) (hi : i ≤ 28) (hj : j ≤ 28) :
    At B (28+29*h) ((x*B^(i+29*f))*(y*B^(28-j+29*g)))
      (if i=j ∧ f+g=h then x*y else 0) (|x| * |y|) := by
  have z := monomial hB (x*y) (i+29*f+(28-j+29*g)) (28+29*h)
  rw [pow_add B (i+29*f),abs_mul] at z
  simp only [collision i j f g h hi hj] at z
  rw [mul_mul_mul_comm]
  exact z

#print axioms At.unique
#print axioms product
end Uniform2754.WarmReplayDigit
