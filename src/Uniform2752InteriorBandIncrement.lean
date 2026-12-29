import Uniform2752InteriorBandRowEval

/-! Adding an item to a tariff row adds at least its contribution
at nonnegative integer prices. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandPrice (prodAt)
set_option autoImplicit false

def change (k : Label) (v : ℕ) (p : Label × ℕ) :=
  if p.1 == k then (k,p.2+v) else p

theorem increment (x : List ℕ) (r : Row) (k : Label) (v : ℕ) :
    evaluate x r + (if r.any (·.1 == k) then v * prodAt x k else 0) ≤
      evaluate x (r.map (change k v)) := by
  induction r with
  | nil => simp [evaluate]
  | cons p r ih =>
    obtain ⟨a,b⟩ := p
    have cons (q : Label × ℕ) (s : Row) :
        evaluate x (q :: s) = q.2 * prodAt x q.1 + evaluate x s := rfl
    rw [List.map_cons,cons,cons,List.any_cons]
    by_cases h : a = k
    · subst a
      simp only [change,beq_self_eq_true,if_true,Bool.true_or,add_mul]
      omega
    simp only [change,beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,if_false,Bool.false_or]
    omega

theorem add_eval (x : List ℕ) (r : Row) (k : Label) (v : ℕ) :
    evaluate x r + v * prodAt x k ≤ evaluate x (radd r k v) := by
  unfold radd
  split
  · rename_i h
    have up := increment x r k v
    rw [if_pos h] at up
    exact up
  simp [evaluate]

#print axioms add_eval
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
