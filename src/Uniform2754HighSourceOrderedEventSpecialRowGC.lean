import Uniform2754HighSourceOrderedEventSpecialRowsG
import Uniform2754HighSourceOrderedEventSpecialHyps
import Uniform2754HighSourceOrderedEventOrdFinal
/-!
`GC <= 13/10` for a row from a checked table (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`row_gc_le` : for the row `(u, q, z)` at scale `N`, a table with `TabOK`, the `FlN`/`klN` positivity, `Cg Gamma n 0 <= 15/13`, and the one input `hwo`
(the ordinary side `wo <= 3/10 - 2/13`), `GC n 0 empty <= 13/10`: `special_hyps` supplies the special block of `GC_le_13_10`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem row_gc_le {N N' u q : ℕ} {z : Bool} {tab : ℕ → ℕ → Bool → ℕ} {GamN : ℕ → ℕ} (hN : 0 < N) (hN' : 0 < N') (hu : 0 < u)
    (hq : 0 < q)
    (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (hcc : ∀ a, (roots a).card ≤ ccf a)
    (hpos : ∀ t, t < 46 → 0 < FlN N' (rowWl N' u q z) t ∧ 0 < klN N' (rowWl N' u q z) t)
    (hT : TabOK N tab (specAN N N' u q z) (specBN N N' u q z) (specPP N u q z) GamN)
    (n : ℕ) (hn : n ≤ 46)
    (hCg : Cg (fun s => (GamN s : ℚ) / (N : ℚ) ^ 4) n 0 ≤ 15 / 13)
    (hwo : wo (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0) n ≤
      3 / 10 - 2 / 13) :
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
  have hF0 : ∀ t, 0 ≤ Frow w t := fun t => hr.hF t
  have hFpos : ∀ t, 0 < Frow w t := Frow_pos w hw0 h46pos
  have h46 : Frow w 46 = (q : ℚ) * rowR u z 46 := Frow_46 w
  have hF : ∀ t, t < 46 → Frow w t = ((q : ℚ) * rowR u z t + Frow w (t + 1)) ^ 2 :=
    fun t ht => Frow_rec w ht
  have hwl : ∀ t, ((rowWl N u q z t : ℕ) : ℚ) ≤ N * ((q : ℚ) * rowR u z t) :=
    fun t => rowWl_le z t hu
  have hwu : ∀ t, (N : ℚ) * ((q : ℚ) * rowR u z t) ≤ (rowWu N u q z t : ℚ) :=
    fun t => rowWu_ge z t hu
  have hwl' : ∀ t, ((rowWl N' u q z t : ℕ) : ℚ) ≤ N' * ((q : ℚ) * rowR u z t) :=
    fun t => rowWl_le z t hu
  have hwu' : ∀ t, (N' : ℚ) * ((q : ℚ) * rowR u z t) ≤ (rowWu N' u q z t : ℚ) :=
    fun t => rowWu_ge z t hu
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hNq' : (0 : ℚ) < N' := by exact_mod_cast hN'
  have hpp : ∀ t, t < 46 → pp (q : ℚ) (rowR u z) (Frow w) t ≤
      (specPP N u q z t : ℚ) / N :=
    fun t ht => pp_le_ppuN hN hw0 hF0 hwl hwu h46 hF ht
  have hcard : ∀ t, (roots t).card ≤ 1 := by
    intro t
    refine le_trans (hcc t) ?_
    unfold ccf; split_ifs <;> omega
  have hr46 : ∀ t, 45 < t → roots t = ∅ := by
    intro t ht
    have h := hcc t
    have : ccf t = 0 := by unfold ccf; rw [if_neg (by omega)]
    rw [this] at h
    exact Finset.card_eq_zero.mp (by omega)
  -- the bounds on a and b
  have haN : ∀ t, t ≤ 45 → max ((Frow w t)⁻¹ - 1) 0 ≤ (specAN N N' u q z t : ℚ) / N := by
    intro t ht
    obtain ⟨hFl, _⟩ := hpos t (by omega)
    have hl := (FlN_le hN' hw0 hF0 hwl' hwu' h46 hF (t := t) (by omega)).1
    have hFp := hFpos t
    have hFlq : (0 : ℚ) < (FlN N' (rowWl N' u q z) t : ℚ) := by exact_mod_cast hFl
    have h1 : (Frow w t)⁻¹ ≤ (N' : ℚ) / (FlN N' (rowWl N' u q z) t : ℚ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hFp hFlq]
      linarith
    have hc := le_ceil_div (N * N') (FlN N' (rowWl N' u q z) t) hFl
    have hc' : (N : ℚ) * N' ≤ (FlN N' (rowWl N' u q z) t : ℚ) * (specAN N N' u q z t : ℚ) := by
      have e : specAN N N' u q z t = (N * N' + FlN N' (rowWl N' u q z) t - 1) /
          FlN N' (rowWl N' u q z) t := by
        unfold specAN; rw [if_neg (by omega)]
      rw [e]
      exact_mod_cast hc
    have h2 : (N' : ℚ) / (FlN N' (rowWl N' u q z) t : ℚ) ≤ (specAN N N' u q z t : ℚ) / N := by
      rw [div_le_div_iff₀ hFlq hNq]
      linarith
    refine max_le ?_ ?_
    · have : (0 : ℚ) ≤ (N' : ℚ) / (FlN N' (rowWl N' u q z) t : ℚ) := by positivity
      linarith
    · have : (0 : ℚ) ≤ (specAN N N' u q z t : ℚ) / N := by positivity
      exact this
  have hbN : ∀ t, t ≤ 45 → max (((q : ℚ) * rowR u z t + Frow w (t + 1))⁻¹ - 1) 0 ≤
      (specBN N N' u q z t : ℚ) / N := by
    intro t ht
    obtain ⟨_, hkl⟩ := hpos t (by omega)
    have hl := klN_le (N := N') (wl := rowWl N' u q z) (wu := rowWu N' u q z) hN' hw0 hF0
      hwl' hwu' h46 hF (s := t) (by omega)
    have hkp : (0 : ℚ) < (q : ℚ) * rowR u z t + Frow w (t + 1) :=
      add_pos_of_nonneg_of_pos (hw0 t) (hFpos _)
    have hklq : (0 : ℚ) < (klN N' (rowWl N' u q z) t : ℚ) := by exact_mod_cast hkl
    have h1 : ((q : ℚ) * rowR u z t + Frow w (t + 1))⁻¹ ≤
        (N' : ℚ) / (klN N' (rowWl N' u q z) t : ℚ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hkp hklq]
      linarith
    have hc := le_ceil_div (N * N') (klN N' (rowWl N' u q z) t) hkl
    have hc' : (N : ℚ) * N' ≤ (klN N' (rowWl N' u q z) t : ℚ) * (specBN N N' u q z t : ℚ) := by
      have e : specBN N N' u q z t = (N * N' + klN N' (rowWl N' u q z) t - 1) /
          klN N' (rowWl N' u q z) t := by
        unfold specBN; rw [if_neg (by omega)]
      rw [e]
      exact_mod_cast hc
    have h2 : (N' : ℚ) / (klN N' (rowWl N' u q z) t : ℚ) ≤ (specBN N N' u q z t : ℚ) / N := by
      rw [div_le_div_iff₀ hklq hNq]
      linarith
    refine max_le ?_ ?_
    · have : (0 : ℚ) ≤ (N' : ℚ) / (klN N' (rowWl N' u q z) t : ℚ) := by positivity
      linarith
    · have : (0 : ℚ) ≤ (specBN N N' u q z t : ℚ) / N := by positivity
      exact this
  obtain ⟨hS0, hΓ1, hGam, hHit, hEv, hGen⟩ := special_hyps hr roots path bit hp N tab
    (specAN N N' u q z) (specBN N N' u q z) (specPP N u q z) GamN
    (fun s => le_max_right _ _) (fun s => le_max_right _ _) hr0 hrr hr46 hT haN hbN
    (fun t ht => hpp t (by omega))
  exact GC_le_13_10 hr roots (Stab N tab path bit) (fun s => (GamN s : ℚ) / (N : ℚ) ^ 4)
    (fun s => le_max_right _ _) (fun s => le_max_right _ _) hcard hS0 hΓ1 hGam hHit hEv hGen n hCg hwo

#print axioms row_gc_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
