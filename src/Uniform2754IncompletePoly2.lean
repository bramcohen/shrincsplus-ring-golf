import Uniform2754IncompleteWordEval
/-!
Packed coefficient tables for the slot polynomials of the Incomplete suffix (judeallred-f1, CH40b).

A slot polynomial has three indices: names `j`, reused names `l`, early names `e`.  A table
`P : P2` keeps `j` and `e` as list positions (`look P j e`, from `IncompleteWordEval`) and packs the
`l` coefficients into one number, the polynomial in `Λ` evaluated at a point `x`.  Multiplying by
a power of the name or early variable is a shift of positions, and multiplying by a polynomial in
`Λ` is multiplying the numbers by its value at `x`, so the kernel does one multiplication where
the coefficient lists would need a convolution.  The operations, each with its `look` lemma:

* `addLL` (`look_addLL`), `scale2` (a scalar multiple);
* `shiftJ2`, `shiftE2`: multiplication by a power of the name or of the early variable;
* `sumIdx2`: the sum of an indexed family over a list.

`cauchy` is the identity behind the packing: the value at `x` of a product of two polynomials in
`Λ` of bounded supports is the product of their values.
-/
namespace Uniform2754.IncompletePoly2

open Finset IncompleteWordEval

abbrev P2 := List (List ℕ)

theorem getD_map0 {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) (d' : β) (h : f d = d') :
    (l.map f).getD i d' = f (l.getD i d) := by
  induction l generalizing i with
  | nil => simpa using h.symm
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) (d' : β) (h : i < l.length) :
    (l.map f).getD i d' = f (l.getD i d) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i (by simpa using h)

theorem getD_ge {α : Type} (l : List α) (i : ℕ) (d : α) (h : l.length ≤ i) : l.getD i d = d := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp at h
    | succ i => simpa using ih i (by simpa using h)

theorem getD_replicate_append {α : Type} (m : ℕ) (d : α) (P : List α) (j : ℕ) :
    (List.replicate m d ++ P).getD j d = if m ≤ j then P.getD (j - m) d else d := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    cases j with
    | zero => simp [List.replicate_succ]
    | succ j =>
      rw [List.replicate_succ, List.cons_append, List.getD_cons_succ, ih]
      simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

theorem look_nil (j e : ℕ) : look [] j e = 0 := by simp [look]

def scale2 (c : ℕ) (P : P2) : P2 := P.map (List.map (c * ·))

theorem look_scale2 (c : ℕ) (P : P2) (j e : ℕ) : look (scale2 c P) j e = c * look P j e := by
  unfold look scale2
  rw [getD_map0 _ P j [] [] rfl, getD_map0 _ _ e 0 0 (Nat.mul_zero c)]

def shiftJ2 (m : ℕ) (P : P2) : P2 := List.replicate m [] ++ P

theorem look_shiftJ2 (m : ℕ) (P : P2) (j e : ℕ) :
    look (shiftJ2 m P) j e = if m ≤ j then look P (j - m) e else 0 := by
  unfold look shiftJ2
  rw [getD_replicate_append]
  split_ifs
  · rfl
  · simp

def shiftE2 (k : ℕ) (P : P2) : P2 := P.map fun layer => List.replicate k 0 ++ layer

theorem look_shiftE2 (k : ℕ) (P : P2) (j e : ℕ) :
    look (shiftE2 k P) j e = if k ≤ e then look P j (e - k) else 0 := by
  unfold look shiftE2
  by_cases hj : j < P.length
  · rw [getD_map_lt _ P j [] [] hj, getD_replicate_append]
  · rw [getD_ge _ j [] (by simpa using hj), getD_ge P j [] (by simpa using hj)]
    split_ifs <;> simp

/-- The sum of `f (k + i) x_i` over a list. -/
def sumIdx2 {α : Type} (f : ℕ → α → P2) : List α → ℕ → P2
  | [], _ => []
  | x :: xs, k => addLL (f k x) (sumIdx2 f xs (k + 1))

theorem look_sumIdx2 {α : Type} (f : ℕ → α → P2) (d : α) (xs : List α) (k j e : ℕ) :
    look (sumIdx2 f xs k) j e = ∑ i ∈ range xs.length, look (f (k + i) (xs.getD i d)) j e := by
  induction xs generalizing k with
  | nil => simp [sumIdx2, look_nil]
  | cons x xs ih =>
    rw [sumIdx2, look_addLL, ih, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    congr 1
    exact sum_congr rfl fun i _ => by rw [add_assoc, add_comm 1 i]

/-- **The packing identity.**  For `f` supported on `[0, a]` and `g` on `[0, b]` with `a + b ≤ N`,
the value at `x` of the convolution is the product of the values. -/
theorem cauchy (f g : ℕ → ℕ) (a b N x : ℕ) (hf : ∀ i, a < i → f i = 0) (hg : ∀ k, b < k → g k = 0)
    (hN : a + b ≤ N) :
    ∑ l ∈ range (N + 1), (∑ i ∈ range (l + 1), f i * g (l - i)) * x ^ l
      = (∑ i ∈ range (a + 1), f i * x ^ i) * ∑ k ∈ range (b + 1), g k * x ^ k := by
  have hsub : range (a + 1) ⊆ range (N + 1) := range_subset_range.mpr (by omega)
  calc ∑ l ∈ range (N + 1), (∑ i ∈ range (l + 1), f i * g (l - i)) * x ^ l
      = ∑ l ∈ range (N + 1), ∑ i ∈ range (l + 1), f i * g (l - i) * x ^ (i + (l - i)) := by
        refine sum_congr rfl fun l _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    _ = ∑ i ∈ range (N + 1), ∑ k ∈ range (N + 1 - i), f i * g k * x ^ (i + k) :=
        sum_range_diag_flip (N + 1) fun i k => f i * g k * x ^ (i + k)
    _ = ∑ i ∈ range (a + 1), ∑ k ∈ range (N + 1 - i), f i * g k * x ^ (i + k) := by
        refine (sum_subset hsub fun i _ hi => ?_).symm
        rw [mem_range, not_lt] at hi
        exact sum_eq_zero fun k _ => by rw [hf i (by omega), zero_mul, zero_mul]
    _ = ∑ i ∈ range (a + 1), ∑ k ∈ range (b + 1), f i * g k * x ^ (i + k) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        refine (sum_subset (range_subset_range.mpr (by omega)) fun k _ hk => ?_).symm
        rw [mem_range, not_lt] at hk
        rw [hg k (by omega), mul_zero, zero_mul]
    _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [pow_add]; ring

end Uniform2754.IncompletePoly2
