import Uniform2753ScreenRates

/-!
The low 144 bits select a word rank and a carry, as in decodeHWotsTarget.
A skip changes which ranks are accepted, leaving the modulus and the carry
intervals intact. This argument works with any bijective unranking of the
original words. The final bound is for independent uniform draws.
-/

namespace Uniform2753.CountScreen
open Finset Rates

/-- Inputs with the requested carry and one of the specified ranks. -/
def draws (space copies nx ct c : ℕ) (ranks : Finset ℕ) :=
  (range space).filter fun x =>
    x < copies * ct * nx ∧ x / nx % ct = c ∧ x % nx ∈ ranks

theorem draws_card {space copies nx ct c : ℕ} (hn : 0 < nx) (hc : c < ct)
    (room : copies * ct * nx ≤ space) {ranks : Finset ℕ} (hr : ranks ⊆ range nx) :
    (draws space copies nx ct c ranks).card = copies * ranks.card := by
  have ht : 0 < ct := Nat.zero_lt_of_lt hc
  let pack (a : ℕ × ℕ) := a.2 + (c + a.1 * ct) * nx
  have unpack (a : ℕ × ℕ) (ha : a ∈ range copies ×ˢ ranks) :
      pack a / nx = c + a.1 * ct ∧ pack a % nx = a.2 := by
    have hd := mem_range.mp (hr (mem_product.mp ha).2)
    simp only [pack, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hd, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd, and_self]
  have bound (x : ℕ) : x / nx / ct < copies ↔ x < copies * ct * nx := by
    rw [Nat.div_lt_iff_lt_mul ht, Nat.div_lt_iff_lt_mul hn]
  conv_rhs => rw [← card_range copies, ← card_product]
  unfold draws
  refine card_bij' (fun x _ => (x / nx / ct, x % nx)) (fun a _ => pack a) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨-, h, -, hrank⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_range.mpr ((bound x).mpr h), hrank⟩
  · intro a ha
    obtain ⟨q, d⟩ := unpack a ha
    have lt : pack a < copies * ct * nx := by
      rw [← bound, q, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hc, zero_add]
      exact mem_range.mp (mem_product.mp ha).1
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le lt room), lt,
      by rw [q, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc],
      by rw [d]; exact (mem_product.mp ha).2⟩
  · intro x hx
    have carry := (mem_filter.mp hx).2.2.1
    change x % nx + (c + x / nx / ct * ct) * nx = x
    rw [← carry, Nat.mod_add_div', Nat.mod_add_div']
  · intro a ha
    obtain ⟨q, d⟩ := unpack a ha
    rw [q, d, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hc, zero_add]

namespace Row
variable (r : Row)

def goodRanks (unrank : ℕ → r.Word) :=
  (range r.words.card).filter fun i => r.Screened (unrank i)

theorem goodRanks_card (unrank : ℕ → r.Word)
    (bij : Set.BijOn unrank ↑(range r.words.card) ↑r.words) :
    (r.goodRanks unrank).card = r.selected.card := by
  refine card_bij (fun i _ => unrank i) ?_ ?_ ?_
  · intro i hi
    exact (r.mem_selected _).mpr (mem_filter.mp hi).2
  · intro i hi j hj h
    exact bij.injOn (mem_filter.mp hi).1 (mem_filter.mp hj).1 h
  · intro d hd
    have h := (r.mem_selected d).mp hd
    obtain ⟨i, hi, rfl⟩ := bij.surjOn ((r.mem_words d).mpr h.1)
    exact ⟨i, mem_filter.mpr ⟨hi, h⟩, rfl⟩

end Row

/-- The carry count is still the largest that fits the original rank space. -/
theorem carry_room {l : ℕ} (hl : l < 4) :
    carries l * (layer l).words.card ≤ 131 * 2^120 ∧
    131 * 2^120 < (carries l + 1) * (layer l).words.card ∧
    hits * carries l * (layer l).words.card < 2^144 := by
  rw [(counts hl).1]
  exact (show ∀ i < 4, carries i * examined i ≤ 131 * 2^120 ∧
    131 * 2^120 < (carries i + 1) * examined i ∧
    hits * carries i * examined i < 2^144 by decide +kernel) l hl

/-- Exact fractions for a uniform draw and for a rejection conditional on a
matching carry. The rank space uses all words, including those skipped. -/
theorem draw_rates {l c : ℕ} (hl : l < 4) (hc : c < carries l)
    (unrank : ℕ → (layer l).Word)
    (bij : Set.BijOn unrank ↑(range (layer l).words.card) ↑(layer l).words) :
    let r := layer l
    let all := draws (2^144) hits r.words.card (carries l) c (range r.words.card)
    let ok := draws (2^144) hits r.words.card (carries l) c (r.goodRanks unrank)
    (ok.card : ℚ) / 2^144 = chance r.selected.card ∧
      ((all \ ok).card : ℚ) / all.card = reject r.words.card r.selected.card := by
  have pos : 0 < (layer l).words.card :=
    lt_of_lt_of_le (gates hl).1 (gates hl).2.1
  have count {ranks : Finset ℕ} (hr : ranks ⊆ range (layer l).words.card) :=
    draws_card pos hc (carry_room hl).2.2.le hr
  have sub : (layer l).goodRanks unrank ⊆ range (layer l).words.card := filter_subset _ _
  have inc : draws (2^144) hits (layer l).words.card (carries l) c ((layer l).goodRanks unrank) ⊆
      draws (2^144) hits (layer l).words.card (carries l) c (range (layer l).words.card) := by
    intro x hx
    obtain ⟨h, a, b, d⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h, a, b, sub d⟩
  dsimp only
  rw [card_sdiff_of_subset inc, count sub, count (Finset.Subset.refl _),
    Row.goodRanks_card _ _ bij, card_range, ← Nat.mul_sub_left_distrib]
  refine ⟨rfl, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by norm_num [hits] : (hits : ℚ) ≠ 0)]
  rfl

/-- Fraction of uniform tuples in which every draw misses the accepted set. -/
def missFraction (s ok : Finset ℕ) (n : ℕ) : ℚ :=
  ((Fintype.piFinset (fun _ : Fin n => s \ ok)).card : ℚ) /
    (Fintype.piFinset (fun _ : Fin n => s)).card

theorem missFraction_eq (s ok : Finset ℕ) (n : ℕ) :
    missFraction s ok n = (((s \ ok).card : ℚ) / s.card) ^ n := by
  simp only [missFraction, Fintype.card_piFinset, prod_const, card_univ,
    Fintype.card_fin, Nat.cast_pow, div_pow]

/-- The two search terms in the stage bound count uniform offer tuples and
uniform tuples already restricted to the requested carry. The shortage term
is the same input as in Uniform2753Bridge. -/
theorem search_bound {l c : ℕ} (hl : l < 4) (hc : c < carries l)
    (unrank : ℕ → (layer l).Word)
    (bij : Set.BijOn unrank ↑(range (layer l).words.card) ↑(layer l).words) :
    let r := layer l
    let all := draws (2^144) hits r.words.card (carries l) c (range r.words.card)
    let ok := draws (2^144) hits r.words.card (carries l) c (r.goodRanks unrank)
    loss l + missFraction (range (2^144)) ok (offers l) + missFraction all ok 14 ≤
      (share l / 10000 : ℚ) / 2 ^ bits l := by
  let ok := draws (2^144) hits (layer l).words.card (carries l) c ((layer l).goodRanks unrank)
  have sub : ok ⊆ range (2^144) := filter_subset _ _
  obtain ⟨p, q⟩ := draw_rates hl hc unrank bij
  have full : (((range (2^144) \ ok).card : ℚ) / (range (2^144)).card) =
      1 - chance (layer l).selected.card := by
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), sub_div, card_range,
      Nat.cast_pow, Nat.cast_ofNat, div_self (by norm_num : (2 : ℚ)^144 ≠ 0), p]
  dsimp only
  rw [missFraction_eq, missFraction_eq, full, q]
  exact stage_share hl

#print axioms draws_card
#print axioms Row.goodRanks_card
#print axioms carry_room
#print axioms draw_rates
#print axioms search_bound
end Uniform2753.CountScreen
