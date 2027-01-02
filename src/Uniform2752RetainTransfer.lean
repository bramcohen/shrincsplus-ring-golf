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

def top (g m : ℕ) : ℕ := if 0 < m then 4 else if 0 < g then 2 else 1

theorem rates_cons (n g m : ℕ) (hm : m ≤ g) :
    rates (n+1) g m = top g m :: rates n (g-1) (m-1) := by
  cases g with
  | zero =>
    have : m = 0 := by omega
    simp [this, rates, top, List.replicate_succ]
  | succ g =>
    have a : min (n+1) (g+1) = min n g + 1 := by omega
    cases m with
    | zero => simp [rates, top, a, List.replicate_succ]
    | succ m =>
      have b : min (min n g + 1) (m+1) = min (min n g) m + 1 := by omega
      simp [rates, top, a, b, List.replicate_succ]

theorem positive_pick (xs : List ℕ) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ pick xs (fun _ i => f i) := by
  induction xs generalizing f with
  | nil => exact hf 0
  | cons a xs ih =>
    rw [pick]
    exact add_nonneg (ih f hf)
      (mul_nonneg (Nat.cast_nonneg _) (ih (fun i => f (i+1)) (fun i => hf _)))

theorem rates_mono (n : ℕ) {g m G M : ℕ} (hm : m ≤ g) (hM : M ≤ G)
    (hg : g ≤ G) (hle : m ≤ M) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) :
    pick (rates n g m) (fun _ i => f i) ≤ pick (rates n G M) (fun _ i => f i) := by
  induction n generalizing g m G M f with
  | zero => simp [rates]
  | succ n ih =>
    rw [rates_cons n g m hm, rates_cons n G M hM, pick, pick]
    have ht : top g m ≤ top G M := by unfold top; split_ifs <;> omega
    have aux (w : ℕ → ℚ) (hw : ∀ i, 0 ≤ w i) :=
      ih (g:=g-1) (m:=m-1) (G:=G-1) (M:=M-1)
        (by omega) (by omega) (by omega) (by omega) w hw
    apply add_le_add (aux f hf)
    exact mul_le_mul (Nat.cast_le.mpr ht) (aux (fun i => f (i+1)) (fun _ => hf _))
      (positive_pick _ (fun i => f (i+1)) (fun _ => hf _)) (Nat.cast_nonneg _)

theorem picks_mono (n : ℕ) {g m G M : ℕ} (hm : m ≤ g) (hM : M ≤ G)
    (hg : g ≤ G) (hle : m ≤ M) (i : ℕ) :
    picks n g m i ≤ picks n G M i := by
  apply (Nat.cast_le (α:=ℚ)).mp
  rw [← mass_rates, ← mass_rates]
  exact rates_mono n hm hM hg hle (fun j => if j=i then 1 else 0) (by
    intro j; split <;> simp)

theorem drop_plain {n i m : ℕ} (hn : n ≤ 28) (hi : i ≤ n)
    (hm : m ≤ 2) (h : check n = true) {g : ℕ} (base : m ≤ g)
    (b : ℕ) (hg : g+b ≤ 28) :
    picks n (g+b) m i ≤ 2^b * picks n g m i := by
  induction b with
  | zero => simp
  | succ b ih =>
    have one := (deletion hn hg hm hi h).1 (by omega)
    rw [Nat.add_succ, Nat.succ_sub_one] at one
    rw [pow_succ', mul_assoc]
    exact one.trans (Nat.mul_le_mul_left 2 (ih (by omega)))

theorem drop_marked {n i : ℕ} (hn : n ≤ 28) (hi : i ≤ n)
    (h : check n = true) {g m : ℕ} (base : m ≤ g)
    (b : ℕ) (hg : g+b ≤ 28) (hm : m+b ≤ 2) :
    picks n (g+b) (m+b) i ≤ 4^b * picks n g m i := by
  induction b with
  | zero => simp
  | succ b ih =>
    have one := (deletion hn hg hm hi h).2 (by omega) (by omega)
    simp only [Nat.add_succ, Nat.succ_sub_one] at one
    rw [pow_succ', mul_assoc]
    exact one.trans (Nat.mul_le_mul_left 4 (ih (by omega) (by omega)))

/-- Bound the sorted assignment coefficient after x marked and y ordinary
    selections on the previous age-three population. -/
theorem transfer {n i : ℕ} (hn : n ≤ 28) (hi : i ≤ n)
    (h : check n = true) {u a v b x y : ℕ}
    (hu : a ≤ u) (hv : b ≤ v) (hx : x ≤ b) (hy : y ≤ v-b)
    (tot : u+v ≤ 28) (marks : a+b ≤ 2) (both : Bool) :
    picks n (if both then u+v else u) (if both then a+b else a) i ≤
      4^x * 2^y * picks n (u+(v-(x+y))) (a+(b-x)) i := by
  let g := u+(v-(x+y))
  let m := a+(b-x)
  have mg : m ≤ g := by unfold m g; omega
  have first : picks n (if both then u+v else u) (if both then a+b else a) i ≤
      picks n (g+y+x) (m+x) i := by
    unfold g m
    cases both <;> simp only [Bool.false_eq_true, if_false, if_true] <;> apply picks_mono <;> omega
  have second := drop_marked hn hi h (g:=g+y) (m:=m) (by omega) x
    (by unfold g; omega) (by unfold m; omega)
  have third := drop_plain hn hi (by unfold m; omega : m ≤ 2) h mg y (by unfold g; omega)
  rw [mul_assoc]
  exact first.trans (second.trans (Nat.mul_le_mul_left _ third))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
