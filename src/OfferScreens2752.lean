import OfferSlots
import Uniform2752SearchRows

/-! At a fixed carry, the two 2,752 screens charge different numbers of
one-block offers on the same uniform tape. Both rates use the full rank
modulus. The wide rule accepts every hit of the strict rule. -/

namespace Uniform2752.Offers
open Alias29.Contest ShrincsGolf Finset
open Uniform2753.CountScreen (Row draws draws_card)
open Uniform2753.CountScreen.Rates (hits)
open Uniform2752.CountScreen (layer newCT unrank unrank_bij accepted_counts selected_ssubset)
open Uniform2752.Bridge (wide strict)
set_option autoImplicit false

/-- The rounded SR entry bounds every finite cap, using the exact
contest rate. The discarded finite-cap correction is nonnegative. -/
theorem price_le_sr {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (hit : Finset X) (n : Nat) (d : Bridge.Data) {i : Nat}
    (eq : mass hit = (Bridge.chance d i : ℝ)) (gate : Bridge.Gates d i) :
    price (blockRate BUDGET_SIGN) hit n ≤ (d.SR i : ℝ) / 10^10 := by
  have z : 1 ≤ (Alt131.ZR : ℝ) := (blockRate_one _).trans rate_le
  have p : mass hit ≤ 1 := by
    rw [mass, div_le_iff₀ (by exact_mod_cast (Fintype.card_pos (α := X))), one_mul]
    exact_mod_cast card_le_univ hit
  obtain ⟨_, _, _, pos, bound⟩ := gate
  have pos' := (Rat.cast_lt (K := ℝ)).mpr pos
  have bound' := (Rat.cast_le (K := ℝ)).mpr bound
  push_cast at pos' bound'
  rw [← eq] at pos' bound'
  calc
    _ ≤ price Alt131.ZR hit n := expect_le_expect fun tape _ =>
      pow_le_pow_left₀ (zero_le_one.trans (blockRate_one _)) rate_le _
    _ ≤ _ := by
      apply (mul_le_mul_iff_right₀ pos').mp
      rw [price_identity, mul_comm _ ((d.SR i : ℝ) / 10 ^ 10)]
      exact (sub_le_self _ (mul_nonneg (pow_nonneg
        (mul_nonneg (zero_le_one.trans z) (sub_nonneg.mpr p)) _) (sub_nonneg.mpr z))).trans bound'

abbrev Draw := Fin (2^144)

def ranks (r : Row) (ok : Finset r.Word) :=
  (range r.words.card).filter fun j => unrank r j ∈ ok

/-- An offer must be in the carry interval and unrank to an accepted word. -/
def accepted (i c : Nat) (ok : Finset (layer i).Word) : Finset Draw :=
  univ.filter fun a => a.val ∈ draws (2^144) hits (layer i).words.card (newCT i) c
    (ranks (layer i) ok)

theorem ranks_size (r : Row) (ok : Finset r.Word) (sub : ok ⊆ r.words) :
    (ranks r ok).card = ok.card := by
  have bij := unrank_bij r
  refine card_bij (fun i _ => unrank r i) (fun _ hi => (mem_filter.mp hi).2) ?_ ?_
  · intro i hi j hj h
    exact bij.injOn (mem_filter.mp hi).1 (mem_filter.mp hj).1 h
  · intro d hd
    obtain ⟨j, hj, rfl⟩ := bij.surjOn (sub hd)
    exact ⟨j, mem_filter.mpr ⟨hj, hd⟩, rfl⟩

variable {i c : Nat}

theorem accepted_size (hi : i < 4) (hc : c < newCT i)
    (ok : Finset (layer i).Word) (sub : ok ⊆ (layer i).words) :
    (accepted i c ok).card = hits * ok.card := by
  let r := layer i
  let t := draws (2^144) hits r.words.card (newCT i) c (ranks r ok)
  have same : (accepted i c ok).card = t.card := by
    refine card_bij (fun a _ => a.val) (fun _ ha => (mem_filter.mp ha).2)
      (fun _ _ _ _ h => Fin.ext h) ?_
    intro x hx
    let a : Draw := ⟨x, mem_range.mp (mem_filter.mp hx).1⟩
    exact ⟨a, mem_filter.mpr ⟨mem_univ a, hx⟩, rfl⟩
  have pos : 0 < r.words.card := by
    have h := CountScreen.checks i hi
    rw [show r.words.card = CountScreen.newNX i from (CountScreen.counts hi).1]
    exact h.1.trans_le (h.2.1.trans h.2.2.1)
  rw [same, show t.card = hits * (ranks r ok).card from
    draws_card pos hc (CountScreen.carry_room hi).2.2.le (filter_subset _ _), ranks_size r ok sub]

def matching (i c : Nat) := univ.filter (fun a : Draw =>
  a.val ∈ CountScreen.allDraws (layer i) (newCT i) c)

def matchChance (i : Nat) : ℚ := ((hits * CountScreen.newNX i : Nat) : ℚ) / 2^144

theorem matching_mass (hi : i < 4) (hc : c < newCT i) :
    mass (matching i c) = (matchChance i : ℝ) := by
  have eq : ranks (layer i) (layer i).words = range (layer i).words.card := by
    exact filter_true_of_mem fun _ h => (unrank_bij (layer i)).mapsTo h
  have all : matching i c = accepted i c (layer i).words := by
    rw [accepted, eq]
    rfl
  rw [mass, all, accepted_size hi hc _ (Subset.refl _), (CountScreen.counts hi).1,
    Fintype.card_fin, matchChance]
  push_cast
  norm_num

def broad (i c : Nat) := accepted i c (layer i).admissible
def narrow (i c : Nat) := accepted i c (layer i).selected

theorem narrow_eq (i c : Nat) :
    narrow i c = univ.filter (fun a : Draw =>
      a.val ∈ CountScreen.selectedDraws (layer i) (newCT i) c) := by
  have eq : ranks (layer i) (layer i).selected = (layer i).goodRanks (unrank (layer i)) := by
    ext j
    simp only [ranks, Row.goodRanks, mem_filter, Row.mem_selected]
  rw [narrow, accepted, eq]
  rfl

theorem broad_subset (i c : Nat) :
    broad i c ⊆ matching i c := by
  intro a ha
  obtain ⟨u, h⟩ := mem_filter.mp ha
  obtain ⟨m, b, e, rank⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨u, mem_filter.mpr ⟨m, b, e, (mem_filter.mp rank).1⟩⟩

theorem row_masses (hi : i < 4) (hc : c < newCT i) :
    mass (broad i c) = (Bridge.chance wide i : ℝ) ∧
      mass (narrow i c) = (Bridge.chance strict i : ℝ) := by
  have sub : (layer i).admissible ⊆ (layer i).words := fun d hd =>
    ((layer i).mem_words d).mpr (((layer i).mem_admissible d).mp hd).1
  unfold mass broad narrow Bridge.chance
  rw [accepted_size hi hc _ sub,
    accepted_size hi hc _ ((selected_ssubset hi).1.trans sub),
    (accepted_counts hi).1, (accepted_counts hi).2, Fintype.card_fin]
  push_cast
  norm_num [hits, Alt131.KH, Alt131.A]

theorem hit_subset (hi : i < 4) (hc : c < newCT i) :
    narrow i c ⊂ broad i c := by
  constructor
  · intro a ha
    obtain ⟨_, h⟩ := mem_filter.mp ha
    obtain ⟨m, b, e, r⟩ := mem_filter.mp h
    obtain ⟨rank, ok⟩ := mem_filter.mp r
    exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨m, b, e, mem_filter.mpr ⟨rank, (selected_ssubset hi).1 ok⟩⟩⟩
  · intro h
    have p : ∀ l < 4, Bridge.chance strict l < Bridge.chance wide l := by decide +kernel
    have lt := (Rat.cast_lt (K := ℝ)).mpr (p i hi)
    rw [← (row_masses hi hc).1, ← (row_masses hi hc).2] at lt
    exact lt.not_ge (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (by positivity))

theorem sr_order : ∀ l < 4, wide.SR l < strict.SR l ∧
    2 ≤ wide.O l ∧ wide.O l = strict.O l := by decide +kernel

/-- Compare both caps on identical draws. The inequality in expectation
is strict even with truncation and the same cap in both rows. -/
theorem both_rows (hi : i < 4) (hc : c < newCT i) :
    let r := blockRate BUDGET_SIGN
    let n := wide.O i
    (∀ tape, used (broad i c) n tape ≤ used (narrow i c) n tape) ∧
    price r (broad i c) n < price r (narrow i c) (strict.O i) ∧
    price r (broad i c) n ≤ (wide.SR i : ℝ) / 10^10 ∧
    price r (narrow i c) (strict.O i) ≤ (strict.SR i : ℝ) / 10^10 := by
  obtain ⟨_, hn, eq⟩ := sr_order i hi
  obtain ⟨a, b⟩ := row_masses hi hc
  have sub := hit_subset hi hc
  refine ⟨used_mono sub.1 _, ?_,
    price_le_sr _ _ _ a (Bridge.gates_wide i hi),
    price_le_sr _ _ _ b (Bridge.gates_strict i hi)⟩
  rw [← eq]
  exact price_lt (Real.one_lt_rpow (by norm_num) (by norm_num [BUDGET_SIGN])) sub hn

/-- The pointwise comparison and the published SR bounds also hold
when the scan stops after any given number of matched rejections. -/
theorem with_slots (hi : i < 4) (hc : c < newCT i) (k : Nat) :
    let r := blockRate BUDGET_SIGN
    let m := matching i c
    let n := wide.O i
    (∀ tape, spent m (broad i c) n k tape ≤ spent m (narrow i c) n k tape) ∧
    slotPrice r m (broad i c) n k ≤ (wide.SR i : ℝ) / 10^10 ∧
    slotPrice r m (narrow i c) (strict.O i) k ≤ (strict.SR i : ℝ) / 10^10 := by
  obtain ⟨_, _, w, s⟩ := both_rows hi hc
  have sub := (hit_subset hi hc).1
  have incl := broad_subset i c
  exact ⟨spent_mono sub _ _ _, (slotPrice_le incl (blockRate_one _) _ _).trans w,
    (slotPrice_le (sub.trans incl) (blockRate_one _) _ _).trans s⟩

#print axioms price_le_sr
#print axioms ranks_size
#print axioms accepted_size
#print axioms matching_mass
#print axioms narrow_eq
#print axioms broad_subset
#print axioms row_masses
#print axioms hit_subset
#print axioms sr_order
#print axioms both_rows
#print axioms with_slots
end Uniform2752.Offers
