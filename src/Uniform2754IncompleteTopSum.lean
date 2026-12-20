import Uniform2754IncompleteTopEval
/-!
The cut-32 step of the Incomplete suffix from the seed, as a sum of natural numbers, against the
table sums (judeallred-f1, CH40b).

`KN` is the value of one penalty group of the cut-32 block at a state `(k, A, U)`, written with the
indices of `IncompleteBlockFold.groupValue` (word size `a`, good flag, mask, monomial `(j, l, e)`,
kept names `y`, survivors `i`, returns `r`) and with every factor replaced by its integer
numerator: the seed table `Vs`, the return counts `C(a - i, r) rho^r`, the rounded word table, the
digits of the mask tables and the weight `wt y`.  The seed has no name in the latest word and none
in the two oldest windows, so the reuse step keeps a single term.

`KN_le` bounds `KN` by the sum that `IncompleteTopEval.rows_spec` reads off the kernel-checked
rows.  The proof is index bookkeeping: the returns and the reused names are correlations
(`conv_reflect`), and the monomial indices `(j, e, y)` are determined by the target state and one
free index, which a shift by the `a - k` fresh names maps onto the row index of the table.
-/
namespace Uniform2754.IncompleteTopEval

open Finset IncompleteCells IncompletePoly2 IncompleteWordEval IncompleteMaskEval IncompleteSolveCert
  IncompleteMaskData IncompleteSlotEval

theorem sum_map_le (s t : Finset ℕ) (f H : ℕ → ℕ) (n : ℕ)
    (h : ∀ j ∈ s, j + n ∈ t ∧ f j ≤ H (j + n)) : ∑ j ∈ s, f j ≤ ∑ j' ∈ t, H j' := by
  have := sum_ite_map_le s t (fun _ => True) f H n (fun j hj _ => h j hj)
  simpa using this

theorem sum_cond_le (s t : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] (f f' : ℕ → ℕ)
    (h : ∀ i ∈ s, c i → i ∈ t ∧ f i ≤ f' i) :
    ∑ i ∈ s, (if c i then f i else 0) ≤ ∑ i ∈ t, f' i := by
  have := sum_ite_le_sum_ite s t c (fun _ => True) f f' (fun i hi hc => ⟨(h i hi hc).1, trivial, (h i hi hc).2⟩)
  simpa using this

section Sum

variable (rho lo hi k : ℕ) (Vs : List (List ℕ)) (MT : Bool → List (List P2))
  (Wk : Bool → List (List (List ℕ)))

/-- The returns of `a - i` departed names against the seed row `i`, at `y` kept and `l` reused names. -/
def retN (a i l y : ℕ) : ℕ :=
  ∑ r ∈ range (min (a - i) (hi - l) + 1),
    if lo ≤ y + l + r ∧ y + l + r ≤ hi ∧ i + (y + l + r) ≤ 29 then look Vs i (y + l + r) * binF rho (a - i) r else 0

/-- One penalty group of the cut-32 block on the seed at the state `(k, A, U)`, in numerators. -/
def KN (A U : ℕ) : ℕ :=
  ∑ a ∈ range 30, ∑ good : Bool, ∑ m ∈ range 16, ∑ j ∈ range (29 - a + 1), ∑ l ∈ range (j + 1),
    ∑ e ∈ range (j + 1), ∑ y ∈ range 30,
      if l ≤ min hi (29 - a) ∧ k ≤ a ∧ y + j + a ≤ 29 ∧ A = a - k + e ∧ U = j - e + y then
        (∑ i ∈ range (a + 1), wq k Wk good a m i * retN rho lo hi Vs a i l y)
          * dg W (look (tabAt (MT good) a m) j e) l * wt y
      else 0

/-- The packed row of a word size and mask correlated with a mask cell, at `y` kept names. -/
def Gc (good : Bool) (a m j e y : ℕ) : ℕ :=
  conv (dg W (Qn k Wk (pnaDef rho lo hi Vs) good a m)) (dg W (look (tabAt (MT good) a m) j e)) (hi - y)

/-- The term of row `j'` of the table at the state `(k, A, U)`. -/
def Hc (A U : ℕ) (good : Bool) (a m j' : ℕ) : ℕ :=
  if j' ≤ U + A ∧ U + A - j' ≤ hi ∧ a - k ≤ j' ∧ a - k ≤ A then
    Gc rho lo hi k Vs MT Wk good a m (j' - (a - k)) (A - (a - k)) (U + A - j') * wt (U + A - j')
  else 0

variable (hrho : rho ≤ 8) (hhi : hi ≤ 29) (hV : ∀ i h, look Vs i h < 2 ^ BV)
  (hW : ∀ good a m i, a < 30 → m < 16 → i ≤ a → wq k Wk good a m i < 2 ^ BW)
  (hPok : paOk (pnaDef rho lo hi Vs) = true)
  (hM : ∀ good, ∀ a ≤ 29, ∀ m < 16, cellsOk (hm W Bb 30) (tabAt (MT good) a m) = true)

theorem retN_zero (a i l y : ℕ) (h : hi < y + l) : retN rho lo hi Vs a i l y = 0 := by
  unfold retN
  refine sum_eq_zero fun r _ => ?_
  rw [if_neg (by omega)]

include hrho hhi hV in
theorem retN_le (a i l y : ℕ) (ha : a < 30) (hia : i ≤ a) (hs : y + l ≤ hi) :
    retN rho lo hi Vs a i l y ≤ dg W (pq (pnaDef rho lo hi Vs) a i) (hi - (y + l)) := by
  rw [pq_pna_dg rho hrho lo hi Vs hhi hV a i (y + l) ha hia hs]
  unfold retN
  refine sum_cond_le _ _ _ _ _ fun r _ hc => ⟨mem_range.mpr (by omega), ?_⟩
  unfold vsG
  rw [if_pos hc]

include hrho hhi hV hW hPok in
theorem q_le (good : Bool) (a m l y : ℕ) (ha : a < 30) (hm : m < 16) (hs : y + l ≤ hi) :
    ∑ i ∈ range (a + 1), wq k Wk good a m i * retN rho lo hi Vs a i l y
      ≤ dg W (Qn k Wk (pnaDef rho lo hi Vs) good a m) (hi - (y + l)) := by
  rw [Qn_dg k Wk _ hW (paOk_spec _ hPok) (pq_pna_zero rho lo hi Vs) _ _ _ _ ha hm]
  calc ∑ i ∈ range (a + 1), wq k Wk good a m i * retN rho lo hi Vs a i l y
      ≤ ∑ i ∈ range (a + 1), wq k Wk good a m i * dg W (pq (pnaDef rho lo hi Vs) a i) (hi - (y + l)) :=
        sum_le_sum fun i hi' => Nat.mul_le_mul_left _
          (retN_le rho lo hi Vs hrho hhi hV a i l y ha (by rw [mem_range] at hi'; omega) hs)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun _ _ _ => Nat.zero_le _

include hrho hhi hV hW hPok in
/-- The reused names of the monomials of one cell, contracted: one correlation. -/
theorem l_le (good : Bool) (a m j e y : ℕ) (ha : a < 30) (hm : m < 16) (hy : y ≤ hi) :
    ∑ l ∈ range (j + 1), (if l ≤ min hi (29 - a) then
        (∑ i ∈ range (a + 1), wq k Wk good a m i * retN rho lo hi Vs a i l y)
          * dg W (look (tabAt (MT good) a m) j e) l else 0)
      ≤ Gc rho lo hi k Vs MT Wk good a m j e y := by
  set Q := Qn k Wk (pnaDef rho lo hi Vs) good a m with hQ
  set g := dg W (look (tabAt (MT good) a m) j e) with hg
  have e1 : Gc rho lo hi k Vs MT Wk good a m j e y = ∑ l ∈ range (hi - y + 1), dg W Q (hi - (y + l)) * g l := by
    unfold Gc
    rw [← conv_reflect (fun s => dg W Q (hi - s)) g hi y hy]
    refine conv_congr _ _ _ _ _ (fun u hu => ?_) (fun _ _ => rfl)
    show dg W Q u = dg W Q (hi - (hi - u))
    rw [show hi - (hi - u) = u by omega]
  rw [e1]
  calc ∑ l ∈ range (j + 1), (if l ≤ min hi (29 - a) then
          (∑ i ∈ range (a + 1), wq k Wk good a m i * retN rho lo hi Vs a i l y) * g l else 0)
      ≤ ∑ l ∈ range (j + 1), if y + l ≤ hi then dg W Q (hi - (y + l)) * g l else 0 := by
        refine sum_le_sum fun l _ => ?_
        by_cases hs : y + l ≤ hi
        · rw [if_pos hs]
          split_ifs
          · exact Nat.mul_le_mul_right _ (q_le rho lo hi k Vs Wk hrho hhi hV hW hPok good a m l y ha hm hs)
          · exact Nat.zero_le _
        · rw [if_neg hs]
          split_ifs
          · have : ∑ i ∈ range (a + 1), wq k Wk good a m i * retN rho lo hi Vs a i l y = 0 :=
              sum_eq_zero fun i _ => by rw [retN_zero rho lo hi Vs a i l y (by omega), mul_zero]
            rw [this, zero_mul]
          · exact le_rfl
    _ ≤ ∑ l ∈ range (hi - y + 1), dg W Q (hi - (y + l)) * g l :=
        sum_cond_le _ _ _ _ _ fun l _ hc => ⟨mem_range.mpr (by omega), le_rfl⟩

include hrho hhi hV hW hPok in
theorem lsum_le (good : Bool) (a m j e y A U : ℕ) (ha : a < 30) (hm : m < 16) :
    ∑ l ∈ range (j + 1), (if l ≤ min hi (29 - a) ∧ k ≤ a ∧ y + j + a ≤ 29 ∧ A = a - k + e ∧ U = j - e + y then
        (∑ i ∈ range (a + 1), wq k Wk good a m i * retN rho lo hi Vs a i l y)
          * dg W (look (tabAt (MT good) a m) j e) l * wt y else 0)
      ≤ if (k ≤ a ∧ y + j + a ≤ 29 ∧ A = a - k + e ∧ U = j - e + y) ∧ y ≤ hi then
          Gc rho lo hi k Vs MT Wk good a m j e y * wt y else 0 := by
  by_cases hr : (k ≤ a ∧ y + j + a ≤ 29 ∧ A = a - k + e ∧ U = j - e + y) ∧ y ≤ hi
  · rw [if_pos hr]
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (l_le rho lo hi k Vs MT Wk hrho hhi hV hW hPok good a m j e y ha hm hr.2))
    rw [sum_mul]
    refine sum_congr rfl fun l _ => ?_
    by_cases hl : l ≤ min hi (29 - a)
    · rw [if_pos ⟨hl, hr.1⟩, if_pos hl]
    · rw [if_neg (fun h => hl h.1), if_neg hl, zero_mul]
  · rw [if_neg hr]
    refine le_of_eq (sum_eq_zero fun l _ => ?_)
    by_cases hc : l ≤ min hi (29 - a) ∧ k ≤ a ∧ y + j + a ≤ 29 ∧ A = a - k + e ∧ U = j - e + y
    · rw [if_pos hc]
      have hy : hi < y + l := by
        by_contra hn
        exact hr ⟨hc.2, by omega⟩
      have : ∑ i ∈ range (a + 1), wq k Wk good a m i * retN rho lo hi Vs a i l y = 0 :=
        sum_eq_zero fun i _ => by rw [retN_zero rho lo hi Vs a i l y hy, mul_zero]
      rw [this, zero_mul, zero_mul]
    · rw [if_neg hc]

/-- The monomial indices of one word size and mask, mapped onto the rows of the table. -/
theorem jey_le (good : Bool) (a m A U : ℕ) (ha : a < 30) :
    ∑ j ∈ range (29 - a + 1), ∑ e ∈ range (j + 1), ∑ y ∈ range 30,
        (if (k ≤ a ∧ y + j + a ≤ 29 ∧ A = a - k + e ∧ U = j - e + y) ∧ y ≤ hi then
          Gc rho lo hi k Vs MT Wk good a m j e y * wt y else 0)
      ≤ ∑ j' ∈ range 30, Hc rho lo hi k Vs MT Wk A U good a m j' := by
  refine sum_map_le _ _ _ _ (a - k) fun j hj => ?_
  rw [mem_range] at hj
  refine ⟨mem_range.mpr (by omega), ?_⟩
  rw [← sum_product']
  refine sum_ite_le_single _ _ _ (A - (a - k), U + A - (j + (a - k))) _ ?_
  rintro ⟨e, y⟩ hp hc
  rw [mem_product, mem_range, mem_range] at hp
  dsimp only at hp hc ⊢
  have he : e = A - (a - k) := by omega
  have hy : y = U + A - (j + (a - k)) := by omega
  refine ⟨by rw [he, hy], ?_⟩
  unfold Hc
  rw [if_pos ⟨by omega, by omega, by omega, by omega⟩, Nat.add_sub_cancel, ← he, ← hy]

theorem conv_Af (j' A : ℕ) (κ : Bool × ℕ × ℕ) (t : ℕ) :
    conv (dg W (Af k Wk (pnaDef rho lo hi Vs) j' A κ)) (dg W (Bf k MT j' A κ)) t
      = if κ.2.1 - k ≤ j' ∧ κ.2.1 - k ≤ A then
          conv (dg W (Qn k Wk (pnaDef rho lo hi Vs) κ.1 κ.2.1 κ.2.2))
            (dg W (look (tabAt (MT κ.1) κ.2.1 κ.2.2) (j' - (κ.2.1 - k)) (A - (κ.2.1 - k)))) t
        else 0 := by
  unfold Af Bf
  split_ifs
  · rfl
  · unfold conv
    exact sum_eq_zero fun i _ => by rw [dg_zero, zero_mul]

include hW hPok hM in
/-- Row `j'` of the table, as the sum of its terms. -/
theorem row_eq (A U j' : ℕ) :
    (if j' ≤ U + A then hf hi (look (Tk k MT Wk (pnaDef rho lo hi Vs)) j' A) (U + A - j') else 0)
      = ∑ good : Bool, ∑ a ∈ range 30, ∑ m ∈ range 16, Hc rho lo hi k Vs MT Wk A U good a m j' := by
  have hsum : ∀ t, dg W (look (Tk k MT Wk (pnaDef rho lo hi Vs)) j' A) t
      = ∑ good : Bool, ∑ a ∈ range 30, ∑ m ∈ range 16,
          if a - k ≤ j' ∧ a - k ≤ A then
            conv (dg W (Qn k Wk (pnaDef rho lo hi Vs) good a m))
              (dg W (look (tabAt (MT good) a m) (j' - (a - k)) (A - (a - k)))) t
          else 0 := by
    intro t
    rw [Tk_dg k MT Wk _ hW (paOk_spec _ hPok) (pq_pna_zero rho lo hi Vs) hM]
    unfold idx
    rw [sum_product]
    refine sum_congr rfl fun good _ => ?_
    rw [sum_product]
    exact sum_congr rfl fun a _ => sum_congr rfl fun m _ => conv_Af rho lo hi k Vs MT Wk j' A (good, a, m) t
  unfold hf
  by_cases h1 : j' ≤ U + A
  · by_cases h2 : U + A - j' ≤ hi
    · rw [if_pos h1, if_pos h2, hsum, sum_mul]
      refine sum_congr rfl fun good _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun m _ => ?_
      unfold Hc Gc
      by_cases h3 : a - k ≤ j' ∧ a - k ≤ A
      · rw [if_pos h3, if_pos ⟨h1, h2, h3.1, h3.2⟩]
      · rw [if_neg h3, if_neg (fun h => h3 ⟨h.2.2.1, h.2.2.2⟩), zero_mul]
    · rw [if_pos h1, if_neg h2]
      refine (sum_eq_zero fun good _ => sum_eq_zero fun a _ => sum_eq_zero fun m _ => ?_).symm
      unfold Hc
      rw [if_neg (fun h => h2 h.2.1)]
  · rw [if_neg h1]
    refine (sum_eq_zero fun good _ => sum_eq_zero fun a _ => sum_eq_zero fun m _ => ?_).symm
    unfold Hc
    rw [if_neg (fun h => h1 h.1)]

include hrho hhi hV hW hPok in
theorem agm_le (good : Bool) (a m A U : ℕ) (ha : a < 30) (hm : m < 16) :
    ∑ j ∈ range (29 - a + 1), ∑ l ∈ range (j + 1), ∑ e ∈ range (j + 1), ∑ y ∈ range 30,
      (if l ≤ min hi (29 - a) ∧ k ≤ a ∧ y + j + a ≤ 29 ∧ A = a - k + e ∧ U = j - e + y then
        (∑ i ∈ range (a + 1), wq k Wk good a m i * retN rho lo hi Vs a i l y)
          * dg W (look (tabAt (MT good) a m) j e) l * wt y
      else 0)
      ≤ ∑ j' ∈ range 30, Hc rho lo hi k Vs MT Wk A U good a m j' := by
  refine le_trans ?_ (jey_le rho lo hi k Vs MT Wk good a m A U ha)
  refine sum_le_sum fun j _ => ?_
  refine le_trans (le_of_eq Finset.sum_comm) ?_
  refine sum_le_sum fun e _ => ?_
  refine le_trans (le_of_eq Finset.sum_comm) ?_
  exact sum_le_sum fun y _ => lsum_le rho lo hi k Vs MT Wk hrho hhi hV hW hPok good a m j e y A U ha hm

theorem Hc_comm (A U : ℕ) :
    ∑ j' ∈ range 30, ∑ good : Bool, ∑ a ∈ range 30, ∑ m ∈ range 16, Hc rho lo hi k Vs MT Wk A U good a m j'
      = ∑ a ∈ range 30, ∑ good : Bool, ∑ m ∈ range 16, ∑ j' ∈ range 30, Hc rho lo hi k Vs MT Wk A U good a m j' := by
  generalize Hc rho lo hi k Vs MT Wk A U = H
  calc ∑ j' ∈ range 30, ∑ good : Bool, ∑ a ∈ range 30, ∑ m ∈ range 16, H good a m j'
      = ∑ good : Bool, ∑ j' ∈ range 30, ∑ a ∈ range 30, ∑ m ∈ range 16, H good a m j' := Finset.sum_comm
    _ = ∑ good : Bool, ∑ a ∈ range 30, ∑ j' ∈ range 30, ∑ m ∈ range 16, H good a m j' :=
        sum_congr rfl fun good _ => Finset.sum_comm
    _ = ∑ good : Bool, ∑ a ∈ range 30, ∑ m ∈ range 16, ∑ j' ∈ range 30, H good a m j' :=
        sum_congr rfl fun good _ => sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ range 30, ∑ good : Bool, ∑ m ∈ range 16, ∑ j' ∈ range 30, H good a m j' := Finset.sum_comm

include hrho hhi hV hW hPok hM in
/-- **The group in numerators is at most the table sum.** -/
theorem KN_le (A U : ℕ) :
    KN rho lo hi k Vs MT Wk A U
      ≤ ∑ j' ∈ range 30, if j' ≤ U + A then hf hi (look (Tk k MT Wk (pnaDef rho lo hi Vs)) j' A) (U + A - j') else 0 := by
  rw [sum_congr rfl fun j' _ => row_eq rho lo hi k Vs MT Wk hW hPok hM A U j', Hc_comm]
  unfold KN
  exact sum_le_sum fun a ha => sum_le_sum fun good _ => sum_le_sum fun m hm =>
    agm_le rho lo hi k Vs MT Wk hrho hhi hV hW hPok good a m A U (mem_range.mp ha) (mem_range.mp hm)

/-- States beyond the capacity get nothing. -/
theorem KN_zero (A U : ℕ) (h : 29 < k + A + U) : KN rho lo hi k Vs MT Wk A U = 0 := by
  unfold KN
  refine sum_eq_zero fun a _ => sum_eq_zero fun good _ => sum_eq_zero fun m _ => sum_eq_zero fun j _ =>
    sum_eq_zero fun l _ => sum_eq_zero fun e he => sum_eq_zero fun y _ => ?_
  rw [mem_range] at he
  rw [if_neg (by omega)]

end Sum

#print axioms KN_le

end Uniform2754.IncompleteTopEval
