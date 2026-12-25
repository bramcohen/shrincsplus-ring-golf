import Uniform2752ScreenCensus
import Uniform2753ScreenDraw

/-! Stage bounds for the screened signer. The sums and offer counts are
data. The shortage allowances and 144-bit draw model are those of
Uniform2753ScreenRates. The unranking bijection is now proved. -/

namespace Uniform2752.CountScreen
open Uniform2753.CountScreen (Row draws draws_card missFraction missFraction_eq)
open Uniform2753.CountScreen.Rates
open Finset

/-- Finite arithmetic obligations for one row. The carry test uses the
full rank count, the probability of a hit uses the screened count. -/
def Checks (l : ℕ) (a : Data) : Prop :=
  let p := chance a.screened
  let m := 1 - p
  0 < a.screened ∧ a.screened ≤ a.ns ∧ a.ns ≤ a.nx ∧
    0 < a.carries ∧ a.carries * a.nx ≤ 131 * 2^120 ∧
    131 * 2^120 < (a.carries + 1) * a.nx ∧ hits * a.carries * a.nx < 2^144 ∧
    0 < denominator p ∧
    ((a.multiplier - 1 : ℕ) / 10^10 : ℚ) * denominator p < z * p ∧
    z * p ≤ (a.multiplier / 10^10) * denominator p ∧
    0 ≤ m ∧ a.offers < 2^21 ∧ a.share ≤ 10000 ∧
    loss l + powUpper m 21 a.offers + reject a.nx a.screened ^ 14 ≤
      (a.share / 10000 : ℚ) / 2 ^ bits l

instance (l : ℕ) (a : Data) : Decidable (Checks l a) := by unfold Checks; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem checks : ∀ l < 4, Checks l (data l) := by decide +kernel

theorem carry_room {l : ℕ} (hl : l < 4) :
    newCT l * (layer l).words.card ≤ 131 * 2^120 ∧
    131 * 2^120 < (newCT l + 1) * (layer l).words.card ∧
    hits * newCT l * (layer l).words.card < 2^144 := by
  rw [(counts hl).1]
  obtain ⟨_,_,_,_,lo,hi,room,_⟩ := checks l hl
  exact ⟨lo, hi, room⟩

theorem offer_multiplier {l : ℕ} (hl : l < 4) :
    let p := chance (layer l).selected.card
    let sr := (data l).multiplier
    ((sr - 1 : ℕ) / 10^10 : ℚ) < z * p / denominator p ∧
    z * p / denominator p ≤ (sr / 10^10 : ℚ) := by
  rw [(counts hl).2.2]
  obtain ⟨_,_,_,_,_,_,_,pos,lo,hi,_⟩ := checks l hl
  exact ⟨(lt_div_iff₀ pos).mpr lo, (div_le_iff₀ pos).mpr hi⟩

def allDraws (r : Row) (ct c : ℕ) :=
  draws (2^144) hits r.words.card ct c (range r.words.card)

def selectedDraws (r : Row) (ct c : ℕ) :=
  draws (2^144) hits r.words.card ct c (r.goodRanks (unrank r))

/-- Fractions for a draw from the whole space and for one restricted to
the requested carry. The decoder determines the accepted ranks. -/
theorem draw_rates {r : Row} {a : Data} {l c : ℕ} (hc : c < a.carries)
    (count : Census r a) (check : Checks l a) :
    let ok := selectedDraws r a.carries c
    let all := allDraws r a.carries c
    ((range (2^144) \ ok).card : ℚ) / (range (2^144)).card = 1 - chance a.screened ∧
    ((all \ ok).card : ℚ) / all.card = reject a.nx a.screened := by
  obtain ⟨pos, le, sub, _, _, _, room, _⟩ := check
  obtain ⟨nx, _, ns⟩ := count.counts
  rw [← nx] at room
  have hn : 0 < r.words.card := nx.symm ▸ pos.trans_le (le.trans sub)
  have total : (allDraws r a.carries c).card = hits * r.words.card := by
    rw [allDraws, draws_card hn hc room.le (Finset.Subset.refl _), card_range]
  have good : r.goodRanks (unrank r) ⊆ range r.words.card := filter_subset _ _
  have size : (selectedDraws r a.carries c).card = hits * a.screened := by
    rw [selectedDraws, draws_card hn hc room.le good, Row.goodRanks_card _ _ (unrank_bij r), ns]
  have incl : selectedDraws r a.carries c ⊆ allDraws r a.carries c := by
    intro x hx
    obtain ⟨h, carry, e, ok⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h, carry, e, good ok⟩
  dsimp only
  constructor
  · have whole : selectedDraws r a.carries c ⊆ range (2^144) := filter_subset _ _
    rw [card_sdiff_of_subset whole, Nat.cast_sub (card_le_card whole), size, card_range,
      Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self (by norm_num : (2 : ℚ)^144 ≠ 0)]
    rfl
  · rw [card_sdiff_of_subset incl, total, size, nx, ← Nat.mul_sub_left_distrib, Nat.cast_mul,
      Nat.cast_mul, mul_div_mul_left _ _ (by norm_num [hits] : (hits : ℚ) ≠ 0)]
    rfl

theorem search_bound_of_checks {r : Row} {a : Data} {l c : ℕ} (hc : c < a.carries)
    (count : Census r a) (check : Checks l a) :
    let ok := selectedDraws r a.carries c
    loss l + missFraction (range (2^144)) ok a.offers +
      missFraction (allDraws r a.carries c) ok 14 ≤
        (a.share / 10000 : ℚ) / 2 ^ bits l := by
  obtain ⟨p,q⟩ := draw_rates hc count check
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,hn,_,bound⟩ := check
  dsimp only
  rw [missFraction_eq, missFraction_eq, p, q]
  exact le_trans (add_le_add_left (add_le_add_right (pow_le_upper _ hx _ _ hn) _) _) bound

theorem search_bound {l c : ℕ} (hl : l < 4) (hc : c < newCT l) :
    let ok := selectedDraws (layer l) (newCT l) c
    loss l + missFraction (range (2^144)) ok (data l).offers +
      missFraction (allDraws (layer l) (newCT l) c) ok 14 ≤
        ((data l).share / 10000 : ℚ) / 2 ^ bits l :=
  search_bound_of_checks hc (checked l hl) (checks l hl)

#print axioms checks
#print axioms carry_room
#print axioms offer_multiplier
#print axioms draw_rates
#print axioms search_bound_of_checks
#print axioms search_bound
end Uniform2752.CountScreen
