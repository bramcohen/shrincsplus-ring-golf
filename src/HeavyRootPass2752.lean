import HeavyRootCollect2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Codes
variable {C : Type}

variable (s : Scheme X C) (P : C → Prop)

def score (m : Menu s) := ∑ c ∈ m.picks with P c, s.wt c

def accepts (l : List C) := ∀ c ∈ l, P c

theorem score_nn (m : Menu s) : 0 ≤ score s P m := sum_nonneg fun c _ => s.nn c

theorem multiply (ms : List (Menu s)) :
    (ms.map (score s P)).prod =
      ∑ l ∈ choices s ms, if accepts P l then factor s l else 0 := by
  induction ms with
  | nil => simp [choices,accepts,factor]
  | cons m ms ih =>
    rw [List.map_cons,List.prod_cons,ih,score,sum_filter,sum_mul,choices_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have e : accepts P (c :: l) ↔ P c ∧ accepts P l := by simp [accepts]
    by_cases h : P c <;> by_cases g : accepts P l <;>
      simp [e,h,g,factor]

theorem pay_first (pre post : List (Menu s)) (m : Menu s)
    (other : ∀ a ∈ pre ++ post, 1 ≤ score s P a)
    (A : ℚ) (first : A ≤ score s P m) :
    A ≤ (((pre ++ m :: post).reverse).map (score s P)).prod := by
  have le (ms : List (Menu s)) (sub : ∀ a ∈ ms, a ∈ pre ++ post) :
      1 ≤ (ms.map (score s P)).prod := by
    induction ms with
    | nil => exact le_rfl
    | cons a ms ih =>
      exact one_le_mul_of_one_le_of_one_le (other a (sub a (by simp)))
        (ih fun b hb => sub b (List.mem_cons_of_mem _ hb))
  rw [List.map_reverse,List.prod_reverse,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
  have p := le pre (fun _ h => List.mem_append.mpr (.inl h))
  have q := le post (fun _ h => List.mem_append.mpr (.inr h))
  have n := score_nn s P m
  exact first.trans ((le_mul_of_one_le_right n q).trans
    (le_mul_of_one_le_left (mul_nonneg n (zero_le_one.trans q)) p))
end Codes

#print axioms Codes.score_nn
#print axioms Codes.multiply
#print axioms Codes.pay_first
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
