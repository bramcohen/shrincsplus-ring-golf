import Uniform2754LateExactPrefixBackward
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Move a linear combination of terminal profile costs through the unrounded
backward recursion. The terminal coefficients may depend on the row. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

open Finset
variable {I A : Type} (S : Finset I) (w : I → ℚ)

theorem linear_list (l : List A) (q : A → ℚ) (f : I → A → ℚ) :
    (∑ i ∈ S, w i * (l.map fun a => q a * f i a).sum) =
      (l.map fun a => q a * ∑ i ∈ S, w i * f i a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,ih]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem root_sum (r : Row) (f : I → State → ℚ) :
    (∑ i ∈ S, w i * root r (f i)) = root r (fun s => ∑ i ∈ S, w i * f i s) := by
  exact linear_list S w (List.range (r.lanes+1))
    (fun k => (r.lanes.choose k : ℚ) * ((r.width-1 : ℕ) : ℚ)^(r.lanes-k) / (r.width : ℚ)^r.lanes)
    (fun i k => f i ⟨k,k,false,0,0,{}⟩)

theorem step_sum (price : Price) (r : Row) (t : ℕ) (s : State) (f : I → State → ℚ) :
    (∑ i ∈ S, w i * step price r t (f i) s) =
      step price r t (fun u => ∑ i ∈ S, w i * f i u) s := by
  exact linear_list S w (expand r t s)
    (fun d => amount price r t (s.reset r t) d.1 d.2)
    (fun i d => f i (target r t (s.reset r t) d.1 d.2))

variable (a h z : I → ℕ) (price : Price) (r : Row)

def bill (t : ℕ) (s : State) :=
  ∑ i ∈ S, w i * future price r (a i) (h i) (z i) t s

theorem bill_step {t : ℕ} (le : t ≤ r.last) :
    bill S w a h z price r t = step price r t (bill S w a h z price r (t+1)) := by
  funext s
  unfold bill
  simp only [future_step price r _ _ _ le]
  exact step_sum S w price r t s (fun i => future price r (a i) (h i) (z i) (t+1))

theorem bill_end (s : State) :
    bill S w a h z price r (r.last+1) s =
      ∑ i ∈ S, if compatible r s (a i) (h i) (z i) then w i else 0 := by
  simp only [bill,future,Nat.sub_self,back,terminal,mul_ite,mul_one,mul_zero]

#print axioms bill_step
#print axioms bill_end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
