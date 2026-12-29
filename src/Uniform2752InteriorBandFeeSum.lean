import Uniform2752InteriorBandAverage
import Uniform2752InteriorBandPrice

/-! The total integer fee over the small classes covers the full
product. Large classes are shared by all summands. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandPrice
set_option autoImplicit false

theorem prod_at (v ks : List ℕ) : prodAt v ks = (ks.map fun i => v.getD i 0).prod := by
  suffices h : ∀ a : ℕ, ks.foldl (fun t i => t * v.getD i 0) a =
      a * (ks.map fun i => v.getD i 0).prod by
    simpa [prodAt] using h 1
  induction ks with
  | nil => simp
  | cons i ks ih => intro a; rw [List.foldl_cons,ih,List.map_cons,List.prod_cons,mul_assoc]

theorem split_product (v ks : List ℕ) :
    prodAt v ks = prodAt v (ks.filter (6 ≤ ·)) * prodAt v (ks.filter (· < 6)) := by
  simp only [prod_at]
  induction ks with
  | nil => simp
  | cons i ks ih =>
    simp only [List.getD_eq_getElem?_getD] at ih
    by_cases lo : 6 ≤ i
    · simp [lo,not_lt.mpr lo,ih,mul_assoc]
    simp [lo,not_le.mp lo,ih,mul_left_comm]

def entry (a : ℕ) (top sm : List ℕ) : List Fee :=
  if sm.isEmpty then [((top,0,0),12*a)]
  else sm.map fun i => ((top,i,sm.length),a*(12/sm.length))

def eval (v : List ℕ) (f : Fee) := f.2 * prodAt v f.1.1 * (v.getD f.1.2.1 0)^f.1.2.2

private theorem sum_scale (a : ℕ) (xs : List ℕ) :
    a * xs.sum = (xs.map (fun x => a*x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mul_add,ih]

theorem entry_bound (a : ℕ) (top sm v : List ℕ) (le : sm.length ≤ 4) :
    12*a*prodAt v top*prodAt v sm ≤ ((entry a top sm).map (eval v)).sum := by
  by_cases emp : sm = []
  · subst sm
    simp [entry,eval,prodAt]
  let ys := sm.map fun i => v.getD i 0
  have h := average ys (by simpa [ys] using emp) (by simpa [ys] using le)
  have e := Nat.mul_le_mul_left (a*prodAt v top) h
  rw [← mul_assoc,sum_scale] at e
  unfold entry
  rw [if_neg (by simpa using emp)]
  simp only [ys,List.length_map,List.map_map,Function.comp_def] at e
  rw [prod_at v sm]
  refine le_trans (le_of_eq ?_) (e.trans (le_of_eq ?_))
  · ring
  rw [sum_scale,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,eval]
  ring

#print axioms entry_bound
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
