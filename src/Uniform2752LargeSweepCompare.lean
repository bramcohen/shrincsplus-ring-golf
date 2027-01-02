import Uniform2752LargeSweepRemoval
import Uniform2752LargeSweepCumulant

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
