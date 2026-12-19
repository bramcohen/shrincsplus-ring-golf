import Uniform2754HighSourceOrderedEventOrdLate
import Uniform2754HighSourceOrderedEventOrdNorm2
import Uniform2754HighSourceOrderedEventOrdEarly2
import Uniform2754HighSourceOrderedEventSpecialRowGC2
/-!
The late part of the restricted ordinary side (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.
Imports `OrdLate` (clyde-highdeep), `OrdNorm2`, `OrdEarly2`, `SpecialRowGC2`.

* `woLate2` : `wo2` summed only over the paired pin families supported on dates `>= 10` (`LateQ` of `OrdLate`).
* `woLate2_eq_wo2` : `woLate2 = wo2` (from `wo2_eq_early`); `woLate2_le_wo2` : the inequality alone.
* `GC_le_13_10_late2` : `Cg Γ N 0 <= 15/13`, `LabelledBound2` and `woLate2 <= 3/10 - 2/13` give `GC N 0 empty <= 13/10`.
* `row_gc_le_late2` : `row_gc_le2` with the final hypothesis on `woLate2` instead of `wo2`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The restricted pinned remainder over the paired pin families supported on the dates `>= 10`. -/
def woLate2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ Q ∈ (((Finset.univ : Finset (Fin (N + 1) → Finset Site)).erase (fun _ => ∅)).filter
      (fun Q => Q 0 = ordNodes (roots 0) ∅ ∧ PairedQ roots 0 Q)).filter LateQ,
    Rcrec2 q r F roots a b (pinsOf 0 Q) N N 0 (pinsOf 0 Q)

theorem woLate2_le_wo2 {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (N : ℕ) :
    woLate2 q r F roots a b N ≤ wo2 q r F roots a b N := by
  unfold woLate2 wo2
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun Q _ _ => Rcrec2_nonneg hr roots ha hb _ N _ _ _

section Late2
variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
  (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a})

include hp hr0 hrs in
theorem woLate2_eq_wo2 {q : ℚ} {r F : ℕ → ℚ} {a b : ℕ → ℚ} (N : ℕ) :
    woLate2 q r F roots a b N = wo2 q r F roots a b N := by
  rw [wo2_eq_early (q := q) (r := r) (F := F) (a := a) (b := b) roots path bit hp hr0 hrs N]
  unfold woLate2
  congr 1
  ext Q
  simp only [Finset.mem_filter, LateQ]

include hp hr0 hrs in
theorem GC_le_13_10_late2 {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    {a b : ℕ → ℚ} (Sg : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ Sg t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)
    (N : ℕ) (hCg : Cg Γ N 0 ≤ 15 / 13)
    (hL : LabelledBound2 q r F roots a b N)
    (hwo : woLate2 q r F roots a b N ≤ 3 / 10 - 2 / 13) :
    GC q r F roots a b N 0 ∅ ≤ 13 / 10 :=
  GC_le_13_10_2 hr roots Sg Γ ha hb hroot1 hS0 hΓ1 hGam hHit hEv hGen N hCg hL
    (by rw [← woLate2_eq_wo2 path bit hp roots hr0 hrs N]; exact hwo)

end Late2

theorem row_gc_le_late2 {N N' u q : ℕ} {z : Bool} {tab : ℕ → ℕ → Bool → ℕ} {GamN : ℕ → ℕ} (hN : 0 < N) (hN' : 0 < N') (hu : 0 < u)
    (hq : 0 < q)
    (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (hcc : ∀ a, (roots a).card ≤ ccf a)
    (hpos : ∀ t, t < 46 → 0 < FlN N' (rowWl N' u q z) t ∧ 0 < klN N' (rowWl N' u q z) t)
    (hT : TabOK N tab (specAN N N' u q z) (specBN N N' u q z) (specPP N u q z) GamN)
    (n : ℕ) (hn : n ≤ 46)
    (hCg : Cg (fun s => (GamN s : ℚ) / (N : ℚ) ^ 4) n 0 ≤ 15 / 13)
    (hLab2 : LabelledBound2 (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0) n)
    (hwoL2 : woLate2 (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0) n ≤
      3 / 10 - 2 / 13) :
    GC (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0)
      n 0 ∅ ≤ 13 / 10 :=
  row_gc_le2 hN hN' hu hq path bit hp roots hr0 hrr hcc hpos hT n hn hCg hLab2
    (by rw [← woLate2_eq_wo2 path bit hp roots hr0 hrr n]; exact hwoL2)

#print axioms GC_le_13_10_late2
#print axioms row_gc_le_late2
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
