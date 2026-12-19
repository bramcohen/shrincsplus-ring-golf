import Uniform2754HighSourceOrderedEventOrdCapRow2
import Uniform2754HighSourceOrderedEventOrdLate2
import Uniform2754HighSourceOrderedEventOrdLabProof2
/-!
Capped final row theorem (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names (`*_cap`).
`row_gc_le_late2_cap`, `row_gc_le_final2_cap` : `row_gc_le_late2`, `row_gc_le_final2` with `hCg : Cg <= 21/20` and the late remainder
`hwoL2 : woLate2 <= 3/10 - 1/20` (= 1/4).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem row_gc_le_late2_cap {N N' u q : ℕ} {z : Bool} {tab : ℕ → ℕ → Bool → ℕ} {GamN : ℕ → ℕ} (hN : 0 < N) (hN' : 0 < N') (hu : 0 < u)
    (hq : 0 < q)
    (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (hcc : ∀ a, (roots a).card ≤ ccf a)
    (hpos : ∀ t, t < 46 → 0 < FlN N' (rowWl N' u q z) t ∧ 0 < klN N' (rowWl N' u q z) t)
    (hT : TabOK N tab (specAN N N' u q z) (specBN N N' u q z) (specPP N u q z) GamN)
    (n : ℕ) (hn : n ≤ 46)
    (hCg : Cg (fun s => (GamN s : ℚ) / (N : ℚ) ^ 4) n 0 ≤ 21 / 20)
    (hLab2 : LabelledBound2 (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0) n)
    (hwoL2 : woLate2 (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0) n ≤
      3 / 10 - 1 / 20) :
    GC (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0)
      n 0 ∅ ≤ 13 / 10 :=
  row_gc_le2_cap hN hN' hu hq path bit hp roots hr0 hrr hcc hpos hT n hn hCg hLab2
    (by rw [← woLate2_eq_wo2 path bit hp roots hr0 hrr n]; exact hwoL2)

#print axioms row_gc_le_late2_cap

theorem row_gc_le_final2_cap {N N' u q : ℕ} {z : Bool} {tab : ℕ → ℕ → Bool → ℕ} {GamN : ℕ → ℕ} (hN : 0 < N) (hN' : 0 < N') (hu : 0 < u)
    (hq : 0 < q)
    (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (hcc : ∀ a, (roots a).card ≤ ccf a)
    (hpos : ∀ t, t < 46 → 0 < FlN N' (rowWl N' u q z) t ∧ 0 < klN N' (rowWl N' u q z) t)
    (hT : TabOK N tab (specAN N N' u q z) (specBN N N' u q z) (specPP N u q z) GamN)
    (n : ℕ) (hn : n ≤ 46)
    (hCg : Cg (fun s => (GamN s : ℚ) / (N : ℚ) ^ 4) n 0 ≤ 21 / 20)
    (hwoL2 : woLate2 (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0) n ≤
      3 / 10 - 1 / 20) :
    GC (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0)
      n 0 ∅ ≤ 13 / 10 := by
  set w : ℕ → ℚ := fun t => (q : ℚ) * rowR u z t with hwdef
  have hw0 : ∀ t, 0 ≤ w t := fun t => mul_nonneg (Nat.cast_nonneg _) (rowR_nonneg u z t)
  have h46pos : 0 < w 46 := by
    have h1 : ¬ (isZero u z 46 = true) := by
      unfold isZero
      have : 1024 < u * 2 ^ 46 := by
        have : 2 ^ 46 ≥ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
        nlinarith
      have h2 : Nat.ble (u * 2 ^ 46) 1024 = false := by
        rw [Bool.eq_false_iff]
        intro h
        have := Nat.le_of_ble_eq_true h
        omega
      rw [h2, Bool.and_false]
      exact Bool.false_ne_true
    have hc : 0 < cnt u 46 := by
      unfold cnt
      have : 1 ≤ u * 2 ^ 46 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
      exact Nat.div_pos (by omega) (by norm_num)
    show 0 < (q : ℚ) * rowR u z 46
    unfold rowR
    rw [if_neg h1]
    positivity
  have hr : RatesOK (q : ℚ) (rowR u z) (Frow w) := ratesOK_row w q (rowR u z) (fun t => rfl) hw0 h46pos
  have hcard : ∀ t, (roots t).card ≤ 1 := by
    intro t
    refine le_trans (hcc t) ?_
    unfold ccf; split_ifs <;> omega
  exact row_gc_le_late2_cap hN hN' hu hq path bit hp roots hr0 hrr hcc hpos hT n hn hCg
    (labelledBound2_holds hr roots (fun s => le_max_right _ _) (fun s => le_max_right _ _) hcard n) hwoL2

#print axioms row_gc_le_final2_cap
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
