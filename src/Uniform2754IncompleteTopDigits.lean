import Uniform2754IncompleteCells
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
/-!
More digit lemmas for the packed tables of the Incomplete suffix (judeallred-f1, CH40b).

`Uniform2754IncompleteCells` reads digits of sums of products.  The cut-32 step also shifts and
truncates packed numbers, multiplies them by scalars, and uses two closed forms:

* `dg_div_pow`, `dg_mod_pow`: digits of a quotient by a power of the base and of a remainder.
* `dg_pow_self`: the digits of a power of the base.
* `sum_scalar_val`, `dg_sum_scalar`: digits of a sum of scalar multiples, when no digit carries.
* `dg_binom`: digit `r` of `(1 + c · 2^w)^n` is `C(n, r) c^r`, so that one power holds every
  return count of a word at once.
* `conv_reflect`: a convolution against a reversed sequence is a correlation,
  `Σ_r f (t + r) g r`.  The fold contracts the reused names of a monomial against the names of
  the next vector this way, so one product of two packed numbers gives the contraction at every
  shift.
* `sum_ite_le_sum_ite`, `sum_ite_le_single`, `sum_ite_map_le`: the index bookkeeping used to compare
  the sums of the fold with the sums the tables compute.
-/
namespace Uniform2754.IncompleteCells

open Finset

theorem dg_zero (w l : ℕ) : dg w 0 l = 0 := by unfold dg; simp

theorem dg_div_pow (w N a l : ℕ) : dg w (N / (2 ^ w) ^ a) l = dg w N (l + a) := by
  unfold dg
  rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm]

theorem dg_mod_pow (w N n l : ℕ) (h : l < n) : dg w (N % (2 ^ w) ^ n) l = dg w N l := by
  unfold dg
  have e : (2 ^ w) ^ n = (2 ^ w) ^ l * (2 ^ w) ^ (n - l) := by
    rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self _ (by omega)

theorem dg_pow_self (w : ℕ) (hw : 0 < w) (j l : ℕ) : dg w ((2 ^ w) ^ j) l = if l = j then 1 else 0 := by
  have e : (2 ^ w) ^ j = val w (fun l => if l = j then 1 else 0) (j + 1) := by
    unfold val
    rw [sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self j)) h
  rw [e]
  refine dg_val w _ (j + 1) (fun i => ?_) (fun i hi => ?_) l
  · have : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    split_ifs <;> omega
  · rw [if_neg (by omega)]

/-- A sum of scalar multiples is the number whose digits are the summed multiples. -/
theorem sum_scalar_val {ι : Type} (w n : ℕ) (s : Finset ι) (c B : ι → ℕ)
    (hB : ∀ k ∈ s, B k < (2 ^ w) ^ n) :
    ∑ k ∈ s, c k * B k = val w (fun l => ∑ k ∈ s, c k * dg w (B k) l) n := by
  rw [← val_sum]
  refine sum_congr rfl fun k hk => ?_
  conv_lhs => rw [← val_dg w n (B k) (hB k hk)]
  unfold val
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- **Digits of a sum of scalar multiples**, when the summed multiples stay below `2^w`. -/
theorem dg_sum_scalar {ι : Type} (w n : ℕ) (s : Finset ι) (c B : ι → ℕ)
    (hB : ∀ k ∈ s, B k < (2 ^ w) ^ n) (hX : ∀ l, ∑ k ∈ s, c k * dg w (B k) l < 2 ^ w) (l : ℕ) :
    dg w (∑ k ∈ s, c k * B k) l = ∑ k ∈ s, c k * dg w (B k) l := by
  rw [sum_scalar_val w n s c B hB]
  exact dg_val w _ n hX (fun i hi => sum_eq_zero fun k hk => by
    rw [dg_zero_of_lt w _ n i (hB k hk) hi, mul_zero]) l

/-- One term of the binomial expansion of `(c + 1)^n`. -/
theorem choose_mul_le (c n r : ℕ) : n.choose r * c ^ r ≤ (c + 1) ^ n := by
  by_cases h : r ≤ n
  · have e : (c + 1) ^ n = ∑ m ∈ range (n + 1), n.choose m * c ^ m := by
      have := add_pow c 1 n
      simp only [one_pow, mul_one, Nat.cast_id] at this
      rw [this]
      exact sum_congr rfl fun m _ => mul_comm _ _
    rw [e]
    exact single_le_sum (f := fun m => n.choose m * c ^ m) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le h))
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; positivity

/-- **The returns of a word as one power.** -/
theorem dg_binom (w c n r : ℕ) (h : (c + 1) ^ n < 2 ^ w) :
    dg w ((1 + c * 2 ^ w) ^ n) r = n.choose r * c ^ r := by
  have e : (1 + c * 2 ^ w) ^ n = val w (fun m => n.choose m * c ^ m) (n + 1) := by
    rw [add_comm, add_pow]
    unfold val
    refine sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, Nat.cast_id, ← pow_mul]; ring
  rw [e]
  exact dg_val w _ (n + 1) (fun i => lt_of_le_of_lt (choose_mul_le c n i) h)
    (fun i hi => by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]) r

/-- **Correlation.**  Convolving with a reversed sequence contracts `f` at shift `t` against `g`. -/
theorem conv_reflect (f g : ℕ → ℕ) (N t : ℕ) (ht : t ≤ N) :
    conv (fun u => f (N - u)) g (N - t) = ∑ r ∈ range (N - t + 1), f (t + r) * g r := by
  unfold conv
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have e1 : N - (N - t + 1 - 1 - j) = t + j := by omega
  have e2 : N - t - (N - t + 1 - 1 - j) = j := by omega
  dsimp only
  rw [e1, e2]

theorem conv_congr (f f' g g' : ℕ → ℕ) (l : ℕ) (hf : ∀ i ≤ l, f i = f' i) (hg : ∀ i ≤ l, g i = g' i) :
    conv f g l = conv f' g' l := by
  unfold conv
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [hf i (by omega), hg (l - i) (by omega)]

/-! ### Index bookkeeping -/

/-- A conditional sum is at most a conditional sum over a larger index set and weaker condition. -/
theorem sum_ite_le_sum_ite {ι : Type} (s t : Finset ι) (c c' : ι → Prop) [DecidablePred c]
    [DecidablePred c'] (f f' : ι → ℕ) (h : ∀ i ∈ s, c i → i ∈ t ∧ c' i ∧ f i ≤ f' i) :
    ∑ i ∈ s, (if c i then f i else 0) ≤ ∑ i ∈ t, if c' i then f' i else 0 := by
  rw [← sum_filter, ← sum_filter]
  calc ∑ i ∈ s.filter c, f i ≤ ∑ i ∈ s.filter c, f' i :=
        sum_le_sum fun i hi => by
          rw [mem_filter] at hi
          exact (h i hi.1 hi.2).2.2
    _ ≤ ∑ i ∈ t.filter c', f' i :=
        sum_le_sum_of_subset_of_nonneg (fun i hi => by
          rw [mem_filter] at hi ⊢
          exact ⟨(h i hi.1 hi.2).1, (h i hi.1 hi.2).2.1⟩) fun _ _ _ => Nat.zero_le _

/-- A conditional sum whose condition holds at one index at most. -/
theorem sum_ite_le_single {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → Prop) [DecidablePred c]
    (f : ι → ℕ) (i0 : ι) (v : ℕ) (h : ∀ i ∈ s, c i → i = i0 ∧ f i ≤ v) :
    ∑ i ∈ s, (if c i then f i else 0) ≤ v := by
  calc ∑ i ∈ s, (if c i then f i else 0) ≤ ∑ i ∈ s, if i = i0 then v else 0 :=
        sum_le_sum fun i hi => by
          by_cases hc : c i
          · rw [if_pos hc, if_pos (h i hi hc).1]; exact (h i hi hc).2
          · rw [if_neg hc]; exact Nat.zero_le _
    _ ≤ v := by
        rw [sum_ite_eq' s i0]
        split_ifs <;> omega

/-- A conditional sum mapped injectively into another index set. -/
theorem sum_ite_map_le (s t : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] (f H : ℕ → ℕ) (n : ℕ)
    (h : ∀ j ∈ s, c j → j + n ∈ t ∧ f j ≤ H (j + n)) :
    ∑ j ∈ s, (if c j then f j else 0) ≤ ∑ j' ∈ t, H j' := by
  rw [← sum_filter]
  calc ∑ j ∈ s.filter c, f j ≤ ∑ j ∈ s.filter c, H (j + n) :=
        sum_le_sum fun j hj => by
          rw [mem_filter] at hj
          exact (h j hj.1 hj.2).2
    _ = ∑ j' ∈ (s.filter c).image (· + n), H j' := by
        rw [sum_image]
        intro a _ b _ hab
        exact Nat.add_right_cancel hab
    _ ≤ ∑ j' ∈ t, H j' :=
        sum_le_sum_of_subset_of_nonneg (fun j' hj' => by
          rw [mem_image] at hj'
          obtain ⟨j, hj, rfl⟩ := hj'
          rw [mem_filter] at hj
          exact (h j hj.1 hj.2).1) fun _ _ _ => Nat.zero_le _

#print axioms dg_sum_scalar
#print axioms dg_binom
#print axioms conv_reflect

end Uniform2754.IncompleteCells
