import Uniform2752Draw
import Mathlib.Data.FinEnum

/-! Exact counts of full 256-bit answers passing the two word tests.
Each accepted low draw has 2^112 choices of the unused high bits. -/

namespace Uniform2752.CountScreen.Draw
open Uniform2753.CountScreen (Row draws draws_card)
open Uniform2753.CountScreen.Rates (hits)
open Finset

theorem lift_card {s : Finset ℕ} (hs : s ⊆ range (2^144))
    {f : BitVec 256 → Bool} (hf : ∀ a, f a = true ↔ a.toNat % 2^144 ∈ s) :
    (univ.filter fun a => f a).card = 2^112 * s.card := by
  rw [← card_range (2^112), ← card_product]
  refine card_bij (fun a _ => (a.toNat / 2^144, a.toNat % 2^144)) ?_ ?_ ?_
  · intro a
    rw [mem_filter]
    intro ha
    have h : a.toNat / 2^144 < 2^112 := (Nat.div_lt_iff_lt_mul (by decide)).mpr a.isLt
    rw [mem_product, mem_range]
    exact ⟨h, (hf a).mp ha.2⟩
  · intro a _ b _ e
    obtain ⟨q, r⟩ := Prod.mk.inj e
    apply BitVec.eq_of_toNat_eq
    rw [← Nat.mod_add_div' a.toNat (2^144), q, r, Nat.mod_add_div']
  · rintro ⟨k, i⟩
    rw [mem_product, mem_range]
    rintro ⟨q, hi⟩
    have r : i < 2^144 := mem_range.mp (hs hi)
    let a := BitVec.ofNat 256 (i + k * 2^144)
    have eq : a.toNat = i + k * 2^144 :=
      (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
    have low : a.toNat % 2^144 = i := by
      rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r]
    refine ⟨a, mem_filter.mpr ⟨mem_univ _, (hf a).mpr (low.symm ▸ hi)⟩, ?_⟩
    rw [low, eq, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt r, zero_add]

theorem ranks_card (l : ℕ) (ok : (layer l).Word → Bool) :
    (ranks l ok).card = ((layer l).words.filter fun d => ok d).card := by
  have bij := unrank_bij (layer l)
  refine card_bij (fun i _ => unrank (layer l) i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hr, h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨bij.mapsTo hr, h⟩
  · intro i hi j hj h
    exact bij.injOn (mem_filter.mp hi).1 (mem_filter.mp hj).1 h
  · intro d hd
    obtain ⟨hw, h⟩ := mem_filter.mp hd
    obtain ⟨i, hi, rfl⟩ := bij.surjOn hw
    exact ⟨i, mem_filter.mpr ⟨hi, h⟩, rfl⟩

/-- Count a specified carry and word predicate directly on answers. -/
theorem accept_card {l c : ℕ} (hl : l < 4) (hc : c < newCT l)
    (ok : (layer l).Word → Bool) :
    (univ.filter fun a => accept l c ok a).card =
      2^112 * (hits * ((layer l).words.filter fun d => ok d).card) := by
  have hn : 0 < (layer l).words.card := (counts hl).1.symm ▸ (widths l hl).1
  have sub : ranks l ok ⊆ range (layer l).words.card := filter_subset _ _
  have hs : draws (2^144) hits (layer l).words.card (newCT l) c (ranks l ok) ⊆
      range (2^144) := filter_subset _ _
  rw [lift_card hs (accept_iff hl c ok),
    draws_card hn hc (carry_room hl).2.2.le sub, ranks_card]

local instance (r : Row) (d : r.Word) : Decidable (r.Covers d) := by
  unfold Row.Covers
  infer_instance

def covering (r : Row) (d : r.Word) : Bool := decide (r.Covers d)

theorem covering_card {l c : ℕ} (hl : l < 4) (hc : c < newCT l) :
    (univ.filter fun a => accept l c (covering (layer l)) a).card =
      2^112 * (hits * newNS l) := by
  have e : ((layer l).words.filter fun d => covering (layer l) d) = (layer l).admissible := by
    ext d
    rw [mem_filter, Row.mem_words, Row.mem_admissible, covering, decide_eq_true_eq]
  rw [accept_card hl hc, e, (counts hl).2.1]

theorem screened_card {l c : ℕ} (hl : l < 4) (hc : c < newCT l) :
    (univ.filter fun a => accept l c (fun d => decide ((layer l).Screened d)) a).card =
      2^112 * (hits * (data l).screened) := by
  have e : ((layer l).words.filter fun d => decide ((layer l).Screened d)) =
      (layer l).selected := by
    ext d
    simp only [mem_filter, Row.mem_words, decide_eq_true_eq, Row.mem_selected]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rw [accept_card hl hc, e, (counts hl).2.2]

#print axioms lift_card
#print axioms ranks_card
#print axioms accept_card
#print axioms covering_card
#print axioms screened_card
end Uniform2752.CountScreen.Draw
