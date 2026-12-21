import Uniform2754HighSourceOrderedEventSpecialRowGC2
/-!
Capped row theorem (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names (`*_cap`); nothing integrated is changed.
The exact cap of the special side is `Cg <= 21/20` (the four shared tables have `Cg - 1 <= 0.0446`), so the ordinary side only has to satisfy
`wo2 <= 3/10 - 1/20 = 1/4` instead of `3/10 - 2/13`.
* `GC_le_13_10_cap` : `GC_le_13_10_2` with `hCg : Cg <= 21/20` and `hwo2 : wo2 <= 3/10 - 1/20`.
* `row_gc_le2_cap` : `row_gc_le2` with the same two hypotheses (same proof).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem GC_le_13_10_cap {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F)
    (roots : ℕ → Finset Site) {a b : ℕ → ℚ} (Sg : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (hS0 : ∀ t x, 0 ≤ Sg t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)
    (N : ℕ) (hCg : Cg Γ N 0 ≤ 21 / 20)
    (hL : LabelledBound2 q r F roots a b N)
    (hwo2 : wo2 q r F roots a b N ≤ 3 / 10 - 1 / 20) :
    GC q r F roots a b N 0 ∅ ≤ 13 / 10 := by
  have h := GC_le_Cg_add_wo2_of_labelled hr roots Sg Γ ha hb hroot1 hS0 hΓ1 hGam hHit hEv hGen N hL
  linarith

#print axioms GC_le_13_10_cap

/-- The contribution at zero may be replaced by one because there are no roots there. -/
theorem row_gc_le2_budget (skip : Bool) (cap : ℚ) {N N' u q : ℕ} {z : Bool} {tab : ℕ → ℕ → Bool → ℕ} {GamN : ℕ → ℕ} (hN : 0 < N) (hN' : 0 < N') (hu : 0 < u)
    (hq : 0 < q)
    (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (hcc : ∀ a, (roots a).card ≤ ccf a)
    (hpos : ∀ t, t < 46 → 0 < FlN N' (rowWl N' u q z) t ∧ 0 < klN N' (rowWl N' u q z) t)
    (hT : TabOK N tab (specAN N N' u q z) (specBN N N' u q z) (specPP N u q z) GamN)
    (n : ℕ) (hn : n ≤ 46)
    (hCg : Cg (fun s => if skip ∧ s = 0 then 1 else (GamN s : ℚ) / (N : ℚ) ^ 4) n 0 ≤ cap)
    (hLab2 : LabelledBound2 (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0) n)
    (hwo2 : wo2 (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0) n ≤
      13 / 10 - cap) :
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
  let Γ (s : ℕ) : ℚ := if skip ∧ s = 0 then 1 else (GamN s : ℚ) / (N : ℚ) ^ 4
  have hone (s : ℕ) : 1 ≤ Γ s := by
    unfold Γ
    split
    · exact le_rfl
    · exact hΓ1 s
  have h := GC_le_Cg_add_wo2_of_labelled hr roots (Stab N tab path bit) Γ
    (fun s => le_max_right _ _) (fun s => le_max_right _ _) hcard hS0 hone
    (by
      intro t
      unfold Γ
      split
      · rename_i ht
        simp only [ht.2, hr0, prod_empty, le_refl]
      · exact hGam t)
    hHit hEv hGen n hLab2
  exact h.trans ((add_le_add hCg hwo2).trans (by linarith only))

theorem row_gc_le2_cap {N N' u q : ℕ} {z : Bool} {tab : ℕ → ℕ → Bool → ℕ} {GamN : ℕ → ℕ} (hN : 0 < N) (hN' : 0 < N') (hu : 0 < u)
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
    (hwo2 : wo2 (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0) n ≤
      3 / 10 - 1 / 20) :
    GC (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0)
      n 0 ∅ ≤ 13 / 10 := by
  exact row_gc_le2_budget false (21/20) hN hN' hu hq path bit hp roots hr0 hrr hcc hpos hT
    n hn (by simpa only [Bool.false_eq_true, false_and, if_false] using hCg) hLab2 (by rw [show (13:ℚ)/10 - 21/20 = 3/10 - 1/20 by norm_num]; exact hwo2)

#print axioms row_gc_le2_budget
#print axioms row_gc_le2_cap
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
