import Uniform2754HighSourceOrderedEventSpecialBuild
import Uniform2754HighSourceOrderedEventCk4
/-!
The special side for the eight model rows (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`okSpec N N' u q z` : natural-number checks on the row `(u, q, z)`: the lower bounds `FlN`, `klN` at scale `N'` are positive
(dates `< 46`), and `13 * prod_(s < 46) GamF s <= 15 * (N^4)^46`, i.e. `prod Gamma <= 1 + 2/13`.
`special_row_le` : under `okSpec`, for the chain's roots (`roots 0 = empty`, `roots (a+1) <= {rt a}`, `|roots a| <= ccf a`) and every `n <= 46`,
the connected special histories (`Conn` and `SpecH` from the empty slice) weigh at most `2/13`.
The `a` is bounded at scale `N'` because `F_t` is below `1/N` at early dates (`aN = ceil (N N' / FlN' t)`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def specPP (N u q : ℕ) (z : Bool) (t : ℕ) : ℕ := ppuN N (rowWl N u q z) (rowWu N u q z) t

def specAN (N N' u q : ℕ) (z : Bool) (t : ℕ) : ℕ :=
  if FlN N' (rowWl N' u q z) t = 0 then 0
  else (N * N' + FlN N' (rowWl N' u q z) t - 1) / FlN N' (rowWl N' u q z) t

def specBN (N N' u q : ℕ) (z : Bool) (t : ℕ) : ℕ :=
  if klN N' (rowWl N' u q z) t = 0 then 0
  else (N * N' + klN N' (rowWl N' u q z) t - 1) / klN N' (rowWl N' u q z) t

def okSpec (N N' u q : ℕ) (z : Bool) : Prop :=
  (∀ t, t < 46 → 0 < FlN N' (rowWl N' u q z) t ∧ 0 < klN N' (rowWl N' u q z) t) ∧
  13 * (∏ s ∈ Finset.range 46,
      GamF N (specPP N u q z) (specAN N N' u q z) (specBN N N' u q z) s) ≤ 15 * (N ^ 4) ^ 46

instance okSpec_dec (N N' u q : ℕ) (z : Bool) : Decidable (okSpec N N' u q z) := by
  unfold okSpec; infer_instance

theorem Cg_eq_prod (Γ : ℕ → ℚ) : ∀ n t, Cg Γ n t = ∏ s ∈ Finset.range n, Γ (t + s) := by
  intro n
  induction n with
  | zero => intro t; simp [Cg]
  | succ n ih =>
    intro t
    rw [Finset.prod_range_succ', show Cg Γ (n + 1) t = Γ t * Cg Γ n (t + 1) from rfl, ih (t + 1)]
    rw [mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun s _ => by rw [show t + 1 + s = t + (s + 1) by ring]

theorem Cg_mono (Γ : ℕ → ℚ) (h1 : ∀ s, 1 ≤ Γ s) : ∀ n t, Cg Γ n t ≤ Cg Γ (n + 1) t := by
  intro n
  induction n with
  | zero =>
    intro t
    show 1 ≤ Γ t * 1
    rw [mul_one]; exact h1 t
  | succ n ih =>
    intro t
    show Γ t * Cg Γ n (t + 1) ≤ Γ t * Cg Γ (n + 1) (t + 1)
    exact mul_le_mul_of_nonneg_left (ih (t + 1)) (by linarith [h1 t])

theorem Cg_le_of_le (Γ : ℕ → ℚ) (h1 : ∀ s, 1 ≤ Γ s) {n m : ℕ} (h : n ≤ m) :
    Cg Γ n 0 ≤ Cg Γ m 0 := by
  have hm : Monotone (fun k => Cg Γ k 0) := monotone_nat_of_le_succ fun k => Cg_mono Γ h1 k 0
  exact hm h

theorem special_row_le {N N' u q : ℕ} {z : Bool} (hN : 0 < N) (hN' : 0 < N') (hu : 0 < u)
    (hq : 0 < q)
    (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅)
    (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a}) (hcc : ∀ a, (roots a).card ≤ ccf a)
    (hok : okSpec N N' u q z) (n : ℕ) (hn : n ≤ 46) :
    ∑ c ∈ (((Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => Conn c)).filter
        (fun c => SpecH roots 0 n ∅ c)),
      HW (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
        (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
        (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0)
        n 0 ∅ c ≤ 2 / 13 := by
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
    obtain ⟨hFl, _⟩ := hok.1 t (by omega)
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
    obtain ⟨_, hkl⟩ := hok.1 t (by omega)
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
  have hmain := special_side_table hr roots path bit hp N
    (buildTab N (specPP N u q z) (specAN N N' u q z) (specBN N N' u q z))
    (specAN N N' u q z) (specBN N N' u q z) (specPP N u q z)
    (GamF N (specPP N u q z) (specAN N N' u q z) (specBN N N' u q z))
    (fun s => le_max_right _ _) (fun s => le_max_right _ _)
    (fun t => pairsOf_roots_zero (hcard t)) hr0 hrr hr46
    (buildTab_ok N (specPP N u q z) (specAN N N' u q z) (specBN N N' u q z) hN)
    haN hbN (fun t ht => hpp t (by omega)) n hn
  refine le_trans hmain ?_
  -- the numeric check
  set Γ : ℕ → ℚ := fun s =>
    (GamF N (specPP N u q z) (specAN N N' u q z) (specBN N N' u q z) s : ℚ) / (N : ℚ) ^ 4 with hΓ
  have hΓ1 : ∀ s, 1 ≤ Γ s := by
    intro s
    rw [hΓ]
    show 1 ≤ (GamF N (specPP N u q z) (specAN N N' u q z) (specBN N N' u q z) s : ℚ) / (N : ℚ) ^ 4
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (buildTab_ok N (specPP N u q z) (specAN N N' u q z) (specBN N N' u q z) hN).hG1 s
  have h46le := Cg_le_of_le Γ hΓ1 hn
  rw [Cg_eq_prod Γ 46 0] at h46le
  have hnum := hok.2
  have hq46 : ∏ s ∈ Finset.range 46, Γ (0 + s) =
      ((∏ s ∈ Finset.range 46,
        GamF N (specPP N u q z) (specAN N N' u q z) (specBN N N' u q z) s : ℕ) : ℚ) /
        (((N ^ 4) ^ 46 : ℕ) : ℚ) := by
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    simp only [zero_add, hΓ]
  have hcast : (13 : ℚ) * ((∏ s ∈ Finset.range 46,
        GamF N (specPP N u q z) (specAN N N' u q z) (specBN N N' u q z) s : ℕ) : ℚ) ≤
      15 * (((N ^ 4) ^ 46 : ℕ) : ℚ) := by exact_mod_cast hnum
  have hpos : (0 : ℚ) < (((N ^ 4) ^ 46 : ℕ) : ℚ) := by positivity
  have hprod : ∏ s ∈ Finset.range 46, Γ (0 + s) ≤ 15 / 13 := by
    rw [hq46, div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have hCgn : Cg Γ n 0 ≤ 15 / 13 := le_trans h46le hprod
  show Cg Γ n 0 - 1 ≤ 2 / 13
  linarith

#print axioms special_row_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
