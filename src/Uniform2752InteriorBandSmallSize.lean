import Uniform2752InteriorBandTariff
import Mathlib

/-! A coarse bound for the number of small polynomial terms.
The number of nondecreasing tuples is at most the number of words. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

theorem cwr_length (fuel : ℕ) (ts : List ℕ) (k : ℕ) :
    (cwrAux fuel ts k).length ≤ ts.length^k := by
  induction fuel generalizing ts k with
  | zero => simp [cwrAux]
  | succ f ih =>
    cases k with
    | zero => simp [cwrAux]
    | succ k =>
      cases ts with
      | nil => simp [cwrAux]
      | cons t ts =>
        rw [cwrAux,List.length_append,List.length_map]
        refine le_trans (Nat.add_le_add (ih (t::ts) k) (ih ts (k+1))) ?_
        rw [List.length_cons,pow_succ ts.length,pow_succ (ts.length+1),mul_add,mul_one,add_comm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (Nat.le_succ _) _)) _

theorem flat_length {X Y : Type} (l : List X) (g : X → List Y)
    (u : ℕ) (h : ∀ x ∈ l, (g x).length ≤ u) :
    (l.flatMap g).length ≤ l.length*u := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) (h x List.mem_cons_self)

theorem small_size (d : ℕ) (le : d ≤ 4) : (small d).length ≤ 2000 := by
  unfold small
  split
  · simp
  let l : List ℕ := [1,2,4,8,16,32]
  let g := fun k => ((cwr l (k+1)).filter fun J =>
    (runs J).all fun p => p.2 ≤ W p.1).map fun J => (J,(onto J d).toNat)
  have bound (k : ℕ) : (g k).length ≤ 6^(k+1) := by
    unfold g
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (cwr_length _ l _)
  have total (n : ℕ) : ((List.range n).flatMap g).length ≤
      ((List.range n).map fun k => 6^(k+1)).sum := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,List.length_append,List.map_append,List.sum_append]
      exact Nat.add_le_add ih (by simpa using bound n)
  refine (total d).trans ?_
  interval_cases d <;> decide

#print axioms small_size
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
