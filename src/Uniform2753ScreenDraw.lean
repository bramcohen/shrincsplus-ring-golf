import Uniform2753ScreenRates
namespace Uniform2753.CountScreen
open Finset Rates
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
def missFraction (s ok : Finset ℕ) (n : ℕ) : ℚ :=
 ((Fintype.piFinset (fun _ : Fin n => s \ ok)).card : ℚ) /
  (Fintype.piFinset (fun _ : Fin n => s)).card
theorem missFraction_eq (s ok : Finset ℕ) (n : ℕ) :
  missFraction s ok n = (((s \ ok).card : ℚ) / s.card) ^ n := by
 simp only [missFraction, Fintype.card_piFinset, prod_const, card_univ,
  Fintype.card_fin, Nat.cast_pow, div_pow]
#print axioms draws_card
#print axioms Row.goodRanks_card
end Uniform2753.CountScreen
