import Uniform2752SearchScan
import Uniform2752SearchRows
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
variable {draw : X → ℕ}
theorem Uniform.fraction (u : Uniform draw N copies) {s : Finset ℕ} (hs : s ⊆ range N)
  (ok : Finset ℕ) :
  miss (takeSet draw s) (takeSet draw ok) = ((s \ ok).card : ℚ) / s.card := by
 have eq : takeSet draw s \ takeSet draw ok = takeSet draw (s \ ok) := by
  ext x
  simp [takeSet]
 rw [miss, eq, u.count _ (sdiff_subset.trans hs), u.count _ hs,
  Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by exact_mod_cast u.positive.ne')]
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
omit [DecidableEq X] in
#print axioms Uniform.fraction
#print axioms miss_bound
#print axioms stage_bound
end Uniform2752.OfferScan
