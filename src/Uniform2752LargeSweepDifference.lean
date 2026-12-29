import Uniform2752LargeSweepRemoval

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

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

#print axioms chosen_moment
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
