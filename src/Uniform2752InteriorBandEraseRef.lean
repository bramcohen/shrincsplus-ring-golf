import Uniform2752InteriorBandSieveRef
import Uniform2752InteriorBandEraseSeries

/-! The integer count at each erased width supplies exactly the
linear functional used in the long-completion bound. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveRef (erasures)
set_option autoImplicit false

private theorem accumulate (xs : List ℕ) (a : ℕ) (f : ℕ → ℕ) :
    xs.foldl (fun u x => u + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]

private theorem sum_range (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun u x => u + f x) 0 = ∑ j ∈ range n, f j := by
  rw [accumulate,zero_add,← List.sum_toFinset f List.nodup_range,List.toFinset_range]

theorem table : Erasures erasures := by
  constructor
  · intro d _
    rw [erasures]
  intro i d _
  rw [erasures,sum_range]
  refine sum_congr rfl fun s _ => ?_
  norm_num [Uniform2752InteriorBandSieveRef.width]
  split_ifs <;> ring

theorem erasures_eval (i : ℕ) (f : ℕ → ℚ) :
    ∑ d ∈ range 129, (erasures i d : ℚ) * f d = bins f i 0 := table.eval i f

#print axioms erasures_eval
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
