import Uniform2752SearchScan
import Uniform2752SearchRows

/-! The two miss fractions in the 2,752 search bound dominate exhaustion
on one stream of fresh offers. The projection can discard high bits if
all low words have the same number of preimages. -/

namespace Uniform2752.OfferScan
open Alias29.SignRetry Finset Uniform2752.CountScreen
open Uniform2753.CountScreen (draws_card missFraction missFraction_eq)
open Uniform2753.CountScreen.Rates (loss bits hits)
set_option autoImplicit false

variable {X : Type} [Fintype X] [DecidableEq X] {N copies : ℕ}

def takeSet (draw : X → ℕ) (s : Finset ℕ) : Finset X :=
  univ.filter fun x => draw x ∈ s

structure Uniform (draw : X → ℕ) (N copies : ℕ) : Prop where
  positive : 0 < copies
  fits : ∀ x, draw x < N
  count : ∀ s ⊆ range N, (takeSet draw s).card = copies * s.card

theorem uniform_fin (N : ℕ) : Uniform (fun x : Fin N => x.val) N 1 where
  positive := by decide
  fits x := x.isLt
  count s sub := by
    rw [one_mul]
    refine card_bij (fun a _ => a.val) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ e => Fin.ext e) ?_
    intro x hx
    exact ⟨⟨x,mem_range.mp (sub hx)⟩, mem_filter.mpr ⟨mem_univ _,hx⟩, rfl⟩

variable {draw : X → ℕ}

theorem Uniform.fraction (u : Uniform draw N copies) {s : Finset ℕ} (hs : s ⊆ range N)
    (ok : Finset ℕ) :
    miss (takeSet draw s) (takeSet draw ok) = ((s \ ok).card : ℚ) / s.card := by
  have eq : takeSet draw s \ takeSet draw ok = takeSet draw (s \ ok) := by
    ext x
    simp [takeSet]
  rw [miss, eq, u.count _ (sdiff_subset.trans hs), u.count _ hs,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by exact_mod_cast u.positive.ne')]

/-- One scan supplies both miss terms, even though the second term is
expressed on the smaller set of draws matching the carry. -/
theorem miss_bound (u : Uniform draw N copies) {hit ok : Finset ℕ}
    (inside : hit ⊆ range N) (incl : ok ⊆ hit) (pos : 0 < hit.card)
    (n k : ℕ) :
    failure (visit (takeSet draw hit) (takeSet draw ok)) n k () ≤
      missFraction (range N) ok n + missFraction hit ok k := by
  have sub : takeSet draw ok ⊆ takeSet draw hit := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, incl (mem_filter.mp hx).2⟩
  have hp : 0 < (takeSet draw hit).card := by
    rw [u.count _ inside]
    exact Nat.mul_pos u.positive pos
  have all : takeSet draw (range N) = univ := by
    ext x
    simp [takeSet, u.fits x]
  have full := u.fraction (Subset.refl (range N)) ok
  rw [all] at full
  rw [missFraction_eq, missFraction_eq, ← full, ← u.fraction inside ok]
  exact failure_bound sub hp n k

variable {i c : ℕ}

def matching (draw : X → ℕ) (i c : ℕ) :=
  takeSet draw (allDraws (layer i) (newCT i) c)

def screened (draw : X → ℕ) (i c : ℕ) :=
  takeSet draw (selectedDraws (layer i) (newCT i) c)

/-- The bridge's exact strict row dominates every screen accepting at
least the selected ranks. The existing shortage allowance stays explicit. -/
theorem stage_bound (u : Uniform draw (2^144) copies) (hi : i < 4) (hc : c < newCT i)
    {ok : Finset X} (sub : screened draw i c ⊆ ok) :
    loss i + failure (visit (matching draw i c) ok) (data i).offers 14 () ≤
      stageCost Bridge.strict i := by
  have hn : 0 < (layer i).words.card := by
    obtain ⟨p, a, b, _⟩ := checks i hi
    rw [(counts hi).1]
    exact p.trans_le (a.trans b)
  have pos : 0 < (allDraws (layer i) (newCT i) c).card := by
    rw [allDraws, draws_card hn hc (carry_room hi).2.2.le (Subset.refl _), card_range]
    exact Nat.mul_pos (by decide) hn
  have incl : selectedDraws (layer i) (newCT i) c ⊆ allDraws (layer i) (newCT i) c := by
    intro x hx
    obtain ⟨inRange, cutoff, carry, rank⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨inRange, cutoff, carry, (mem_filter.mp rank).1⟩
  have h := miss_bound u (filter_subset _ _) incl pos (data i).offers 14
  rw [← search_eq_stage hi hc, add_assoc]
  exact add_le_add le_rfl ((failure_mono sub _ _ _).trans h)

/-- At the layer's offer limit and 14 matching rejections, both caps
together fit the reported per-layer share. -/
theorem offer_bound (hi : i < 4) (hc : c < newCT i)
    {ok : Finset (Fin (2^144))} (sub : screened Fin.val i c ⊆ ok) :
    loss i + failure (visit (matching Fin.val i c) ok) (data i).offers 14 () ≤
      ((data i).share / 10000 : ℚ) / 2 ^ bits i :=
  (stage_bound (uniform_fin _) hi hc sub).trans (strict_bound hi)

/-- For the wide rule a matching carry passes if the decoded word covers
the required positions. Every strictly selected word passes this test. -/
def covering (draw : X → ℕ) (i : ℕ) :=
  univ.filter fun x => unrank (layer i) (draw x % (layer i).words.card) ∈ (layer i).admissible

omit [DecidableEq X] in
theorem screened_subset (hi : i < 4) (c : ℕ) (draw : X → ℕ) :
    screened draw i c ⊆ covering draw i := by
  intro x hx
  obtain ⟨_, _, _, rank⟩ := mem_filter.mp (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _, (selected_ssubset hi).1
    (((layer i).mem_selected _).mpr (mem_filter.mp rank).2)⟩

theorem wide_bound (hi : i < 4) (hc : c < newCT i) :
    loss i + failure (visit (matching (Fin.val (n := 2^144)) i c) (covering Fin.val i))
      (data i).offers 14 () ≤ ((data i).share / 10000 : ℚ) / 2 ^ bits i :=
  offer_bound hi hc (screened_subset hi c _)

#print axioms uniform_fin
#print axioms Uniform.fraction
#print axioms miss_bound
#print axioms stage_bound
#print axioms offer_bound
#print axioms screened_subset
#print axioms wide_bound
end Uniform2752.OfferScan
