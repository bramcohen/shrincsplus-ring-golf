import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
/-- Increment from the positive powers of a single new marker. The
index i corresponds to power i+1 in EarlyRates.term. -/
def incr (r w : ℚ) (m : ℕ → ℚ) (k : ℕ) :=
  ∑ i ∈ range k, (k.choose (i+1) : ℚ) * r * w^(i+1) * 2048^i * m (k-(i+1))

theorem incr_power (r w z : ℚ) (k : ℕ) :
    incr r w (fun j => z^j) k = r/2048 * ((z + 2048*w)^k - z^k) := by
  rw [add_comm z,add_pow,sum_range_succ']
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
    add_sub_cancel_right]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow,pow_succ (2048 : ℚ)]
  ring

variable {X : Type}

def moment (S : Finset X) (p z : X → ℚ) (k : ℕ) := ∑ x ∈ S, p x * z x ^ k

theorem incr_moment (S : Finset X) (p z : X → ℚ) (r w : ℚ) (k : ℕ) :
    incr r w (moment S p z) k =
      ∑ x ∈ S, p x * (r/2048 * ((z x + 2048*w)^k - z x^k)) := by
  simp only [← incr_power,incr,moment,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

theorem update (S : Finset X) (p z : X → ℚ) (r w : ℚ) (k : ℕ) :
    moment S p z k + incr r w (moment S p z) k =
      ∑ x ∈ S, p x * ((1-r/2048)*z x^k + (r/2048)*(z x+2048*w)^k) := by
  rw [incr_moment,moment,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring
end
noncomputable section
set_option autoImplicit false
open Finset
/-- Reversing one marker in ascending order uniquely recovers every
moment through the requested degree. Only lower entries are read. -/
theorem recover (r w : ℚ) (m u : ℕ → ℚ) (d : ℕ)
    (remove : ∀ k ≤ d, u k = m k + incr r w m k - incr r w u k) :
    ∀ k ≤ d, u k = m k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have same : incr r w m k = incr r w u k := by
      refine sum_congr rfl fun i hi => ?_
      have lt := mem_range.mp hi
      rw [ih (k-(i+1)) (by omega) (by omega)]
    rw [remove k hk,same,add_sub_cancel_right]

/-- Each designated marker requires at least one unit of degree. -/
def chosen (r : ℚ) (m : ℕ → ℚ) : List ℚ → ℕ → ℚ
  | [] => m
  | w :: ws => incr r w (chosen r m ws)

theorem chosen_zero (r : ℚ) (m : ℕ → ℚ) (ws : List ℚ) (k : ℕ)
    (tooMany : k < ws.length) : chosen r m ws k = 0 := by
  induction ws generalizing k with
  | nil => simp at tooMany
  | cons w ws ih =>
    simp only [List.length_cons] at tooMany
    rw [chosen,incr]
    refine sum_eq_zero fun i hi => ?_
    have lt := mem_range.mp hi
    rw [ih (k-(i+1)) (by omega),mul_zero]

/-- The selected increments preserve the order on nonnegative data. -/
theorem incr_mono {r w : ℚ} (hr : 0 ≤ r) (hw : 0 ≤ w) {m u : ℕ → ℚ}
    (le : ∀ j, m j ≤ u j) (k : ℕ) : incr r w m k ≤ incr r w u k := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le _) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr)
    (pow_nonneg hw _)) (pow_nonneg (by decide) _)
end
noncomputable section
set_option autoImplicit false
open Finset
theorem chosen_append (r : ℚ) (m : ℕ → ℚ) (xs ys : List ℚ) :
    chosen r m (xs ++ ys) = chosen r (chosen r m ys) xs := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append,chosen,ih]

theorem chosen_sub (r a : ℚ) (m n : ℕ → ℚ) (ws : List ℚ) (k : ℕ) :
    chosen r (fun j => a * (m j - n j)) ws k =
      a * (chosen r m ws k - chosen r n ws k) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    simp only [chosen,incr,ih,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by ring

/-- Iterated finite difference at the actual selected weights.
Repeated weights on distinct sites remain distinct list entries. -/
def mixed (r : ℚ) (F : ℚ → ℚ) : List ℚ → ℚ → ℚ
  | [] => F
  | w :: ws => fun z => r/2048 * (mixed r F ws (z+2048*w) - mixed r F ws z)

theorem chosen_mixed (r : ℚ) (ws : List ℚ) (k : ℕ) (z : ℚ) :
    chosen r (fun j => z^j) ws.reverse k = mixed r (fun x => x^k) ws z := by
  induction ws generalizing z with
  | nil => rfl
  | cons w ws ih =>
    rw [List.reverse_cons,chosen_append]
    have base : chosen r (fun j => z^j) [w] =
        (fun j => r/2048 * ((z+2048*w)^j - z^j)) := funext (incr_power r w z)
    rw [base,chosen_sub r (r/2048) (fun j => (z+2048*w)^j) (fun j => z^j)]
    rw [ih,ih,mixed]

theorem chosen_moment {X : Type} (S : Finset X) (p z : X → ℚ)
    (r : ℚ) (ws : List ℚ) (k : ℕ) :
    chosen r (moment S p z) ws k =
      ∑ x ∈ S, p x * mixed r (fun t => t^k) ws.reverse (z x) := by
  simp only [← chosen_mixed,List.reverse_reverse]
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    simp only [chosen,incr,ih,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring
end
noncomputable section
set_option autoImplicit false
open Finset
/-- The four raw moments from the mean and the next three cumulants. -/
def raw (x b f g : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => x
  | 2 => x^2 + b
  | 3 => x^3 + 3*x*b + f
  | 4 => x^4 + 6*x^2*b + 3*b^2 + 4*x*f + g
  | _ => 0

set_option maxHeartbeats 800000 in
theorem raw_update (x b f g r w : ℚ) (k : ℕ) (hk : k ≤ 4) :
    (1-r/2048) * raw x b f g k + r/2048 * raw (x+2048*w) b f g k =
      raw (x+r*w) (b+r*(2048-r)*w^2) (f+r*(2048-r)*(2048-2*r)*w^3)
        (g+r*(2048-r)*(2048^2-6*r*(2048-r))*w^4) k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp only [raw] <;> ring

def powerSum (ws : List ℚ) (k : ℕ) := (ws.map (fun w => w^k)).sum

def cumulant (r : ℚ) (ws : List ℚ) (z : ℚ) (k : ℕ) :=
  raw (z + r*powerSum ws 1) (r*(2048-r)*powerSum ws 2)
    (r*(2048-r)*(2048-2*r)*powerSum ws 3)
    (r*(2048-r)*(2048^2-6*r*(2048-r))*powerSum ws 4) k

/-- The product functional on formal markers. -/
def weighted (r : ℚ) (F : ℚ → ℚ) : List ℚ → ℚ → ℚ
  | [] => F
  | w :: ws => fun z => (1-r/2048) * weighted r F ws z +
      r/2048 * weighted r F ws (z+2048*w)

theorem weighted_raw (r : ℚ) (ws : List ℚ) (z : ℚ) (k : ℕ) (hk : k ≤ 4) :
    weighted r (fun x => x^k) ws z = cumulant r ws z k := by
  induction ws generalizing z with
  | nil =>
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [weighted,cumulant,powerSum,raw]
  | cons w ws ih =>
    simp only [weighted,ih]
    unfold cumulant
    rw [add_right_comm z (2048*w),raw_update _ _ _ _ _ _ k hk]
    simp only [powerSum,List.map_cons,List.sum_cons,pow_one]
    congr 1 <;> ring
end
noncomputable section
set_option autoImplicit false
open Finset
def ordinary (r : ℚ) (ws : List ℚ) (z : ℚ) (k : ℕ) :=
  weighted r (fun t => t^k) ws z

theorem incr_mix (r w a b : ℚ) (m n : ℕ → ℚ) (k : ℕ) :
    incr r w (fun j => a * m j + b * n j) k =
      a * incr r w m k + b * incr r w n k := by
  simp only [incr,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem incr_ordinary (r w : ℚ) (ws : List ℚ) (z : ℚ) (k : ℕ) :
    incr r w (ordinary r ws z) k =
      r/2048 * (ordinary r ws (z+2048*w) k - ordinary r ws z k) := by
  induction ws generalizing z with
  | nil => exact incr_power r w z k
  | cons x xs ih =>
    have eq (t : ℚ) : ordinary r (x::xs) t = fun j =>
        (1-r/2048)*ordinary r xs t j + r/2048*ordinary r xs (t+2048*x) j := rfl
    rw [eq,eq,incr_mix,ih,ih,add_right_comm z (2048*x)]
    ring

theorem chosen_ordinary (r : ℚ) (ws sites : List ℚ) (z : ℚ) (k : ℕ) :
    chosen r (ordinary r ws z) sites.reverse k =
      mixed r (fun t => ordinary r ws t k) sites z := by
  induction sites generalizing z with
  | nil => rfl
  | cons w xs ih =>
    rw [List.reverse_cons,chosen_append]
    have eq : chosen r (ordinary r ws z) [w] =
        (fun j => r/2048 * (ordinary r ws (z+2048*w) j - ordinary r ws z j)) :=
      funext (incr_ordinary r w ws z)
    rw [eq,chosen_sub r (r/2048) (ordinary r ws (z+2048*w)) (ordinary r ws z)]
    rw [ih,ih,mixed]

theorem checked_moment (r : ℚ) (ws sites : List ℚ) (k : ℕ) (hk : k ≤ 4) :
    chosen r (ordinary r ws 0) sites k =
      mixed r (fun t => cumulant r ws t k) sites.reverse 0 := by
  simpa only [List.reverse_reverse,ordinary,weighted_raw r ws _ k hk] using
    chosen_ordinary r ws sites.reverse 0 k
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
