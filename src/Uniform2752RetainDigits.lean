import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Uniform2752RetainRates
import Uniform2752RetainDelete

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Uniform2752.Retain Uniform2752.Retain.Delete
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem evaluated (xs : List ℕ) (x : ℚ) :
    pick xs (fun _ i => x^i) = (xs.map fun (a : ℕ) => 1+(a:ℚ)*x).prod := by
  induction xs with
  | nil => simp [pick]
  | cons a xs ih =>
    rw [pick]
    simp only [List.map_cons, List.prod_cons, pow_succ']
    rw [pick_mul, ih]
    ring

theorem formula (n g m x : ℕ) :
    (∑ i ∈ range (n+1), picks n g m i * x^i) =
    (1+4*x)^min (min n g) m * (1+2*x)^(min n g - min (min n g) m) *
      (1+x)^(n-min n g) := by
  have eq := evaluated (rates n g m) (x : ℚ)
  rw [pick_total, length_rates] at eq
  simp only [mass_rates] at eq
  simp only [rates, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate, Nat.cast_ofNat, Nat.cast_one, one_mul] at eq
  apply Nat.cast_injective (R := ℚ)
  push_cast
  simpa only [mul_assoc] using eq

theorem bounded (n g m i : ℕ) (hn : n ≤ 28) (hi : i < n+1) :
    picks n g m i < radix := by
  have e := formula n g m 1
  simp only [one_pow, mul_one] at e
  refine lt_of_le_of_lt (single_le_sum (f:=picks n g m) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr hi)) ?_
  rw [e]
  let y := min n g
  let z := min y m
  change 5^z * 3^(y-z) * 2^(n-y) < radix
  calc
    _ ≤ 5^z * 5^(y-z) * 5^(n-y) := by gcongr <;> decide
    _ = 5^n := by
      rw [← pow_add, ← pow_add]
      have hy : y ≤ n := min_le_left _ _
      have hz : z ≤ y := min_le_left _ _
      rw [show z+(y-z)+(n-y)=n by omega]
    _ ≤ 5^28 := by gcongr; decide
    _ < radix := by decide +kernel

theorem get_digit {n i : ℕ} (f : ℕ → ℕ) (hi : i < n)
    (room : ∀ j < n, f j < radix) :
    (∑ j ∈ range n, f j * radix^j) / radix^i % radix = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have pos : 0 < radix := by decide
    have lo := room 0 (by omega)
    rw [sum_range_succ', pow_zero, mul_one, add_comm]
    have row (j : ℕ) : f (j+1) * radix^(j+1) = radix * (f (j+1) * radix^j) := by
      rw [pow_succ]; ring
    simp_rw [row]
    rw [← mul_sum]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt lo, zero_add]
      exact ih (fun j => f (j+1)) (by omega) (fun j h => room _ (by omega))

theorem read_picks (n g m i : ℕ) (hn : n ≤ 28) (hi : i ≤ n) :
    digit (word n g m) i = picks n g m i := by
  have eq : word n g m = ∑ j ∈ range (n+1), picks n g m j * radix^j :=
    (formula n g m radix).symm
  rw [digit, eq, Nat.shiftRight_eq_div_pow, pow_mul]
  exact get_digit (picks n g m) (by omega) (bounded n g m · hn ·)

theorem every_elim {f : ℕ → Bool} {n : ℕ} (h : every f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.2
    exact ih h.1 (by omega)

theorem compare_elim {n g m g' m' a i : ℕ} (hn : n ≤ 28) (hi : i ≤ n)
    (h : Uniform2752.Retain.Delete.compare n a (word n g m) (word n g' m') = true) :
    picks n g m i ≤ a * picks n g' m' i := by
  have e := every_elim h i (by omega)
  rw [read_picks _ _ _ _ hn hi, read_picks _ _ _ _ hn hi] at e
  exact Nat.le_of_ble_eq_true e

theorem deletion {n g m i : ℕ} (hn : n ≤ 28) (hg : g ≤ 28) (hm : m ≤ 2)
    (hi : i ≤ n) (h : check n = true) :
    (m < g → picks n g m i ≤ 2 * picks n (g-1) m i) ∧
    (0 < m → m ≤ g → picks n g m i ≤ 4 * picks n (g-1) (m-1) i) := by
  cases g with
  | zero => constructor <;> intros <;> omega
  | succ g =>
    unfold check at h
    have e := every_elim (every_elim h g (by omega)) m (by omega)
    simp only [Bool.and_eq_true] at e
    constructor
    · intro lt
      exact compare_elim hn hi (by simpa only [Nat.add_sub_cancel, if_pos lt] using e.1)
    · intro pos le
      exact compare_elim hn hi (by simpa only [Nat.add_sub_cancel, if_pos (And.intro pos le)] using e.2)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
