import Uniform2752RetainedSelection
import Uniform2752InteriorBandMajorant
import Uniform2752InteriorBandBinom

/-! A Boolean check of `Selection e j b s` and its soundness.

The charge of a prescription `k` is at most the list sum over the polynomial's
terms (`Later.majorant`). For each count list `k` of total at most four,
`entriesOf T k` lists the terms whose weight counts extend `k`. Each entry
holds the natural number `ways · num · 65536^(4-|K|)` and the exponent list
`K`, so the term is that number times `∏ Y^K`, over `2^144`. `table T` collects
these lists for all `k`. `rowTab` compares the sums with the fee and the donor
products in natural numbers. docs/reduction/RetainedSelectionCheck2752.md
records the exact Python check of the same rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
open Finset Contacts Contacts.Sieve Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)
open Uniform2752InteriorBandTariff (Terms binom)
set_option autoImplicit false

namespace SelCheck

/-! ### Count vectors as lists -/

/-- The lists of length `n` with sum at most `m`. -/
def comps : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, m => (List.range (m+1)).flatMap fun x => (comps n (m-x)).map (x :: ·)

theorem mem_comps : ∀ (n m : ℕ) (l : List ℕ), l.length = n → l.sum ≤ m → l ∈ comps n m
  | 0, m, l, h, _ => by
    rw [List.length_eq_zero_iff] at h
    subst h; simp [comps]
  | n+1, m, [], h, _ => by simp at h
  | n+1, m, x :: xs, h, hs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.sum_cons] at hs
    simp only [comps, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq]
    exact ⟨x, by omega, xs, mem_comps n (m-x) xs h (by omega), rfl, rfl⟩

def toCounts (k : List ℕ) : Later.Counts := fun i => k.getD i.val 0

theorem getD_ofFn (f : Fin 8 → ℕ) (i : Fin 8) : (List.ofFn f).getD i.val 0 = f i := by
  simp [List.getD_eq_getElem?_getD]

theorem toCounts_ofFn (k : Later.Counts) : toCounts (List.ofFn k) = k := by
  funext i
  exact getD_ofFn k i

def prod8 (f : Fin 8 → ℕ) : ℕ := f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7

theorem prod8_eq (f : Fin 8 → ℕ) : prod8 f = ∏ i, f i := by
  rw [Fin.prod_univ_eight]; rfl

/-- Entrywise comparison of two lists. -/
def leList : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys => decide (x ≤ y) && leList xs ys
  | [], _ => true
  | _ :: _, [] => false

theorem leList_of : ∀ (a b : List ℕ), a.length = b.length →
    (∀ i, a.getD i 0 ≤ b.getD i 0) → leList a b = true
  | [], _, _, _ => by simp [leList]
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, le => by
    simp only [leList, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by simpa using le 0,
      leList_of xs ys (by simpa using h) (fun i => by simpa using le (i+1))⟩

/-! ### Entries -/

/-- The exponent list of a term's weights. -/
def expo (J : List ℕ) : List ℕ := List.ofFn (Later.vector J)

/-- `Later.ways` with the binomials evaluated by `binom`. -/
def waysFast (r : Later.Kind) (K j : Later.Counts) : ℕ :=
  prod8 fun i => binom (Later.capacity r i - j i) (K i - j i)

theorem waysFast_eq (r : Later.Kind) (K j : Later.Counts) :
    waysFast r K j = Later.ways r K j := by
  unfold waysFast Later.ways Later.choices
  rw [prod8_eq]
  simp only [Later.Parts.exact_binom]

/-- The integer coefficient of a term above `k`. -/
def coef (k : List ℕ) (t : List ℕ × ℕ) : ℕ :=
  waysFast (Later.peak (Later.vector t.1)) (Later.vector t.1) (toCounts k) * t.2 *
    65536 ^ (4 - (expo t.1).sum)

def entriesOf (T : Terms) (k : List ℕ) : List (ℕ × List ℕ) :=
  T.filterMap fun t => if leList k (expo t.1) then some (coef k t, expo t.1) else none

def table (T : Terms) : List (List ℕ × List (ℕ × List ℕ)) :=
  (comps 8 4).map fun k => (k, entriesOf T k)

/-- Every term of `T` has at most four weights. -/
def small (T : Terms) : Bool := T.all fun t => decide ((expo t.1).sum ≤ 4)

def mono (Y : Fin 8 → ℕ) (ex : List ℕ) : ℕ := prod8 fun i => Y i ^ ex.getD i.val 0

def colN (Y : Fin 8 → ℕ) (ents : List (ℕ × List ℕ)) : ℕ :=
  (ents.map fun p => p.1 * mono Y p.2).sum

def marks (e j : ℕ) (b : Bool) (s : ℕ) (k : List ℕ) : ℕ :=
  prod8 fun i => donor e j b s (2+i.val) ^ k.getD i.val 0

/-- The Selection inequalities of one row, in natural numbers, from a table. -/
def rowTab (tab : List (List ℕ × List (ℕ × List ℕ))) (e j : ℕ) (b : Bool) (s : ℕ) : Bool :=
  decide (dated e j b s * 2^97 ≤ (price e j b).price s * donor e j b s 0) &&
  decide (dated e j b (s+1) * 2^97 ≤ (price e j b).price s * donor e j b s 1) &&
  tab.all fun p =>
    if p.1.sum = 0 then
      decide ((dated e j b s + dated e j b (s+1)) * 2^128 + colN (askY e j b s) p.2 ≤
        (price e j b).price s * 2^56)
    else
      decide (colN (askY e j b s) p.2 * 2^(88 + 25 * p.1.sum) ≤
        (price e j b).price s * marks e j b s p.1 * 2^144)

/-! ### Soundness -/

theorem weight_eq : (TK.weight : ℚ) = 2^80 := by
  rw [show TK.weight = 2^80 by decide]; norm_num

/-- The rational value of one term above `k`. -/
def termQ (Y : Fin 8 → ℕ) (k : List ℕ) (t : List ℕ × ℕ) : ℚ :=
  if leList k (expo t.1) then ((coef k t * mono Y (expo t.1) : ℕ) : ℚ) / 2^144 else 0

theorem sum_termQ (Y : Fin 8 → ℕ) (k : List ℕ) (T : Terms) :
    (T.map (termQ Y k)).sum = (colN Y (entriesOf T k) : ℚ) / 2^144 := by
  induction T with
  | nil => simp [colN, entriesOf]
  | cons t T ih =>
    rw [List.map_cons, List.sum_cons, ih]
    unfold termQ entriesOf colN
    rw [List.filterMap_cons]
    split <;> simp [add_div]

theorem getD_expo (J : List ℕ) (i : Fin 8) : (expo J).getD i.val 0 = Later.vector J i :=
  getD_ofFn _ i

theorem sum_expo (J : List ℕ) : (expo J).sum = ∑ i, Later.vector J i := by
  rw [expo, List.sum_ofFn]

theorem units_div (Y : Fin 8 → ℕ) (c : ℕ) (K : Later.Counts) :
    Later.units (fun i => (Y i : ℚ) / c) K =
      ((prod8 fun i => Y i ^ K i : ℕ) : ℚ) / (c : ℚ) ^ (∑ i, K i) := by
  unfold Later.units
  rw [prod8_eq]
  push_cast
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

theorem units_cellQuote (e j : ℕ) (b : Bool) (s : ℕ) (J : List ℕ) :
    Later.units (cellQuote e j b s) (Later.vector J) =
      (mono (askY e j b s) (expo J) : ℚ) / 65536 ^ (expo J).sum := by
  have h := units_div (askY e j b s) 65536 (Later.vector J)
  rw [show (cellQuote e j b s) = fun i => (askY e j b s i : ℚ) / ((65536 : ℕ) : ℚ) by
    funext i; simp [cellQuote]]
  rw [h, sum_expo]
  unfold mono
  simp only [getD_expo]
  norm_num

theorem term_le (e j : ℕ) (b : Bool) (s : ℕ) (k : List ℕ) (hk : k.length = 8)
    (t : List ℕ × ℕ) (sm : (expo t.1).sum ≤ 4) (le : toCounts k ≤ Later.vector t.1) :
    (Later.ways (Later.peak (Later.vector t.1)) (Later.vector t.1) (toCounts k) : ℚ) *
      ((t.2 : ℚ) / TK.weight * Later.units (cellQuote e j b s) (Later.vector t.1)) ≤
      termQ (askY e j b s) k t := by
  have hl : leList k (expo t.1) = true := by
    refine leList_of k (expo t.1) (by simp [expo, hk]) fun i => ?_
    by_cases hi : i < 8
    · have := le ⟨i, hi⟩
      rw [← getD_expo] at this
      exact this
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp [expo]; omega)]
  unfold termQ coef
  rw [if_pos hl, units_cellQuote, weight_eq, ← waysFast_eq]
  apply le_of_eq
  have split : (2:ℚ)^144 = 2^80 * (65536 ^ (expo t.1).sum * 65536 ^ (4 - (expo t.1).sum)) := by
    rw [← pow_add, Nat.add_sub_cancel' sm]; norm_num
  rw [split]
  push_cast
  field_simp

theorem small_mem {T : Terms} (hs : small T = true) (t : List ℕ × ℕ) (ht : t ∈ T) :
    (expo t.1).sum ≤ 4 := by
  unfold small at hs
  rw [List.all_eq_true] at hs
  simpa using hs t ht

theorem column_le {e j : ℕ} {b : Bool} {s : ℕ} {T : Terms}
    (hT : FirstCover.Refresh.termList TK 29 Wave.cap29 Q29.u Q29.d s = T)
    (hs : small T = true) (k : Later.Counts) :
    column e j b s k ≤ (colN (askY e j b s) (entriesOf T (List.ofFn k)) : ℚ) / 2^144 := by
  unfold column
  rw [hT, ← sum_termQ]
  apply Later.majorant
  · intro t _
    unfold termQ
    split <;> positivity
  · intro t ht le
    have := term_le e j b s (List.ofFn k) (by simp) t (small_mem hs t ht)
      (by rwa [toCounts_ofFn])
    rwa [toCounts_ofFn] at this

theorem units_alpha (e j : ℕ) (b : Bool) (s : ℕ) (k : Later.Counts) :
    Later.units (fun i => alpha e j b s (2+i.val)) k =
      (marks e j b s (List.ofFn k) : ℚ) / 2^(25 * (List.ofFn k).sum) := by
  have h := units_div (fun i => donor e j b s (2+i.val)) (2^25) k
  rw [show (fun i : Fin 8 => alpha e j b s (2+i.val)) =
      fun i => ((donor e j b s (2+i.val) : ℕ) : ℚ) / ((2^25 : ℕ) : ℚ) by
    funext i; simp [alpha]]
  rw [h, List.sum_ofFn]
  unfold marks
  simp only [getD_ofFn]
  push_cast
  rw [← pow_mul]

theorem cast_le {a c p q : ℕ} (h : a * 2^q ≤ c * 2^p) :
    (a : ℚ) / 2^p ≤ (c : ℚ) / 2^q := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem selection_of {e j : ℕ} {b : Bool} {s : ℕ} {T : Terms}
    {tab : List (List ℕ × List (ℕ × List ℕ))}
    (hT : FirstCover.Refresh.termList TK 29 Wave.cap29 Q29.u Q29.d s = T)
    (htab : table T = tab) (hs : small T = true) (hr : rowTab tab e j b s = true) :
    Selection e j b s := by
  unfold rowTab at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  obtain ⟨⟨d0, d1⟩, all⟩ := hr
  have at_k (k : Later.Counts) (hk : ∑ i, k i ≤ 4) := by
    have mem : (List.ofFn k, entriesOf T (List.ofFn k)) ∈ tab := by
      rw [← htab, table]
      exact List.mem_map.mpr ⟨_, mem_comps 8 4 _ (by simp) (by rwa [List.sum_ofFn]), rfl⟩
    exact all _ mem
  have hP : fee e j b s = ((price e j b).price s : ℚ) / 2^88 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := at_k 0 (by simp)
    have z : (List.ofFn (0 : Later.Counts)).sum = 0 := by simp
    simp only [z, if_true, decide_eq_true_eq] at h
    have c := column_le (e := e) (j := j) (b := b) hT hs 0
    unfold spot
    rw [hP]
    have key : (dated e j b s : ℚ) / 65536 + (dated e j b (s+1) : ℚ) / 65536 +
        (colN (askY e j b s) (entriesOf T (List.ofFn 0)) : ℚ) / 2^144 ≤
        ((price e j b).price s : ℚ) / 2^88 := by
      have h' : (((dated e j b s + dated e j b (s+1)) * 2^128 +
          colN (askY e j b s) (entriesOf T (List.ofFn 0)) : ℕ) : ℚ) ≤
          (((price e j b).price s * 2^56 : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at h'
      have e1 : (dated e j b s : ℚ) / 65536 + (dated e j b (s+1) : ℚ) / 65536 +
          (colN (askY e j b s) (entriesOf T (List.ofFn 0)) : ℚ) / 2^144 =
          (((dated e j b s : ℚ) + dated e j b (s+1)) * 2^128 +
            colN (askY e j b s) (entriesOf T (List.ofFn 0))) / 2^144 := by ring
      have e2 : ((price e j b).price s : ℚ) / 2^88 = ((price e j b).price s : ℚ) * 2^56 / 2^144 := by
        ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h' (by positivity)
    linarith
  · unfold spot alpha
    rw [hP, div_mul_div_comm]
    exact cast_le (p := 16) (q := 113) (by
      calc dated e j b s * 2^113 = dated e j b s * 2^97 * 2^16 := by ring
        _ ≤ (price e j b).price s * donor e j b s 0 * 2^16 := Nat.mul_le_mul_right _ d0)
  · unfold spot alpha
    rw [hP, div_mul_div_comm]
    exact cast_le (p := 16) (q := 113) (by
      calc dated e j b (s+1) * 2^113 = dated e j b (s+1) * 2^97 * 2^16 := by ring
        _ ≤ (price e j b).price s * donor e j b s 1 * 2^16 := Nat.mul_le_mul_right _ d1)
  · intro k lo hi
    have h := at_k k hi
    have nz : (List.ofFn k).sum ≠ 0 := by rw [List.sum_ofFn]; omega
    simp only [nz, if_false, decide_eq_true_eq] at h
    refine (column_le hT hs k).trans ?_
    rw [hP, units_alpha, div_mul_div_comm, ← pow_add]
    exact cast_le (by
      calc colN (askY e j b s) (entriesOf T (List.ofFn k)) * 2^(88 + 25 * (List.ofFn k).sum)
          ≤ (price e j b).price s * marks e j b s (List.ofFn k) * 2^144 := h
        _ = _ := by ring)

end SelCheck
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
