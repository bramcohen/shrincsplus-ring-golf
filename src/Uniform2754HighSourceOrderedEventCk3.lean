import Uniform2754HighSourceOrderedEventCk2
/-!
The per-date bound and the total of the number checker (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`Xu s = cc s * B1u s`, `Y2u s = B2u * N + B3u + 2 cc s B4u N^2`, `klN s = wl s + FlN (s+1)` (`wl 46` at the horizon),
`T1 s = ceil (M Xu / FlN s)`, `T2 s = ceil (M Y2u / (N^2 klN s))` (0 when the numerator is 0).
* `date_le` : `Bsum' s <= (T1 s + T2 s) / M` when `Xu = 0 or FlN s > 0` and `Y2u = 0 or klN s > 0`.
* `E1_total_le` : `E1R 46 <= (sum over s <= 46 of (T1 s + T2 s)) / M`.
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def klN (N : ℕ) (wl : ℕ → ℕ) (s : ℕ) : ℕ := if s < 46 then wl s + FlN N wl (s + 1) else wl s

def T1 (N : ℕ) (wl : ℕ → ℕ) (ppu cc : ℕ → ℕ) (M s : ℕ) : ℕ :=
  if cc s * B1u N ppu cc s = 0 then 0
  else (M * (cc s * B1u N ppu cc s) + FlN N wl s - 1) / FlN N wl s

def Y2u (N : ℕ) (ppu cc : ℕ → ℕ) (s : ℕ) : ℕ :=
  B2u N ppu cc s * N + B3u N ppu cc s + 2 * cc s * B4u N ppu cc s * N * N

def T2 (N : ℕ) (wl : ℕ → ℕ) (ppu cc : ℕ → ℕ) (M s : ℕ) : ℕ :=
  if Y2u N ppu cc s = 0 then 0
  else (M * Y2u N ppu cc s + N * N * klN N wl s - 1) / (N * N * klN N wl s)

section Date
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) {N : ℕ} (hN : 0 < N) {wl wu : ℕ → ℕ}
  {ppu cc : ℕ → ℕ} (roots : ℕ → Finset Site) (hcc : ∀ a, (roots a).card ≤ cc a)
  (hP : ∀ a s, a ≤ s → s ≤ 46 → PiP q r F a s ≤ (PiPuN N ppu a s : ℚ) / N)

include hr in
theorem B1_nonneg (s : ℕ) : 0 ≤ B1 q r F roots s :=
  Finset.sum_nonneg fun a _ => mul_nonneg (PiP_nonneg hr a s)
    (mul_nonneg (Nat.cast_nonneg _) (Wl_nonneg _))

include hr in
theorem B4_nonneg (s : ℕ) : 0 ≤ B4 q r F roots s :=
  Finset.sum_nonneg fun a _ => mul_nonneg (PiP_nonneg hr a s)
    (mul_nonneg (Nat.cast_nonneg _) (Wl9_nonneg _))

include hr in
theorem B2_nonneg (s : ℕ) : 0 ≤ B2 q r F roots s :=
  Finset.sum_nonneg fun a _ => mul_nonneg (PiP_nonneg hr a s)
    (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun a' _ => mul_nonneg (PiP_nonneg hr a' s)
        (mul_nonneg (Nat.cast_nonneg _) (PB_nonneg _ _ _))))

include hr in
theorem B3_nonneg (s : ℕ) : 0 ≤ B3 q r F roots s :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
    (mul_nonneg
      (Finset.sum_nonneg fun a _ => mul_nonneg (PiP_nonneg hr a j)
        (mul_nonneg (Nat.cast_nonneg _) (by positivity)))
      (Ez_nonneg _))

variable (hw0 : ∀ t, 0 ≤ q * r t) (hF0 : ∀ t, 0 ≤ F t)
  (hwl : ∀ t, (wl t : ℚ) ≤ N * (q * r t)) (hwu : ∀ t, N * (q * r t) ≤ wu t)
  (h46 : F 46 = q * r 46) (hF : ∀ t, t < 46 → F t = (q * r t + F (t + 1)) ^ 2)

include hw0 hF0 hwl hwu h46 hF hN in
theorem klN_le {s : ℕ} (hs : s ≤ 46) : (klN N wl s : ℚ) ≤ N * (q * r s + F (s + 1)) := by
  unfold klN
  by_cases h : s < 46
  · rw [if_pos h]
    have h1 := (FlN_le hN hw0 hF0 hwl hwu h46 hF (t := s + 1) (by omega)).1
    have h2 := hwl s
    push_cast
    linarith
  · rw [if_neg h]
    have h2 := hwl s
    have h3 := hF0 (s + 1)
    have h4 : (0 : ℚ) < N := by exact_mod_cast hN
    nlinarith

include hr hN hcc hP hw0 hF0 hwl hwu h46 hF in
theorem date_le {a b : ℕ → ℚ} (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hale : ∀ s, a s ≤ (F s)⁻¹) (hble : ∀ s, b s ≤ (q * r s + F (s + 1))⁻¹)
    {M : ℕ} (hM : 0 < M) {s : ℕ} (hs : s ≤ 46)
    (hok1 : cc s * B1u N ppu cc s = 0 ∨ 0 < FlN N wl s)
    (hok2 : Y2u N ppu cc s = 0 ∨ 0 < klN N wl s) :
    Bsum' q r F roots (a s) (b s) s ≤
      ((T1 N wl ppu cc M s + T2 N wl ppu cc M s : ℕ) : ℚ) / M := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hMq : (0 : ℚ) < M := by exact_mod_cast hM
  have hcs : ((roots s).card : ℚ) ≤ cc s := by exact_mod_cast hcc s
  have hB1 := B1_le hr hN roots hcc hP hs
  have hB4 := B4_le hr hN roots hcc hP hs
  have hB2 := B2_le hr hN roots hcc hP hs
  have hB3 := B3_le hr hN roots hcc hP hs
  have hB10 := B1_nonneg hr roots s
  have hB40 := B4_nonneg hr roots s
  -- the a-part
  have partA : a s * (((roots s).card : ℚ) * B1 q r F roots s) ≤ (T1 N wl ppu cc M s : ℚ) / M := by
    have hcB : ((roots s).card : ℚ) * B1 q r F roots s ≤ ((cc s * B1u N ppu cc s : ℕ) : ℚ) / N := by
      push_cast
      calc ((roots s).card : ℚ) * B1 q r F roots s ≤ (cc s : ℚ) * ((B1u N ppu cc s : ℚ) / N) :=
            mul_le_mul hcs hB1 hB10 (Nat.cast_nonneg _)
        _ = _ := by ring
    by_cases h0 : cc s * B1u N ppu cc s = 0
    · have hT : T1 N wl ppu cc M s = 0 := by unfold T1; rw [if_pos h0]
      rw [hT]
      rw [h0] at hcB
      simp only [Nat.cast_zero, zero_div] at hcB ⊢
      calc a s * (((roots s).card : ℚ) * B1 q r F roots s) ≤ a s * 0 :=
            mul_le_mul_of_nonneg_left hcB (ha s)
        _ = 0 := by ring
    · have hpos := hok1.resolve_left h0
      have hFl := (FlN_le hN hw0 hF0 hwl hwu h46 hF hs).1
      have hFlq : (0 : ℚ) < (FlN N wl s : ℚ) := by exact_mod_cast hpos
      have hFs : (FlN N wl s : ℚ) / N ≤ F s := by
        rw [div_le_iff₀ hNq]; linarith
      have hinv : (F s)⁻¹ ≤ (N : ℚ) / FlN N wl s := by
        have := one_div_le_one_div_of_le (by positivity : 0 < (FlN N wl s : ℚ) / N) hFs
        simpa [one_div, inv_div] using this
      have haa : a s ≤ (N : ℚ) / FlN N wl s := le_trans (hale s) hinv
      have hX0 : (0 : ℚ) ≤ ((roots s).card : ℚ) * B1 q r F roots s :=
        mul_nonneg (Nat.cast_nonneg _) hB10
      have hceil := le_ceil_div (M * (cc s * B1u N ppu cc s)) (FlN N wl s) hpos
      have hceil' : (M : ℚ) * ((cc s * B1u N ppu cc s : ℕ) : ℚ) ≤
          (FlN N wl s : ℚ) * (T1 N wl ppu cc M s : ℚ) := by
        have h1 : T1 N wl ppu cc M s =
            (M * (cc s * B1u N ppu cc s) + FlN N wl s - 1) / FlN N wl s := by
          unfold T1; rw [if_neg h0]
        rw [h1]
        have := (Nat.cast_le (α := ℚ)).mpr hceil
        push_cast at this ⊢
        exact this
      calc a s * (((roots s).card : ℚ) * B1 q r F roots s) ≤
          ((N : ℚ) / FlN N wl s) * (((roots s).card : ℚ) * B1 q r F roots s) :=
            mul_le_mul_of_nonneg_right haa hX0
        _ ≤ ((N : ℚ) / FlN N wl s) * (((cc s * B1u N ppu cc s : ℕ) : ℚ) / N) :=
            mul_le_mul_of_nonneg_left hcB (by positivity)
        _ = ((cc s * B1u N ppu cc s : ℕ) : ℚ) / FlN N wl s := by field_simp
        _ ≤ (T1 N wl ppu cc M s : ℚ) / M := by
            rw [div_le_div_iff₀ hFlq hMq]
            nlinarith
  -- the b-part
  have partB : b s * (B2 q r F roots s + B3 q r F roots s + ((roots s).card : ℚ) * B4 q r F roots s +
      ((roots s).card : ℚ) * B4 q r F roots s) ≤ (T2 N wl ppu cc M s : ℚ) / M := by
    have hcB4 : ((roots s).card : ℚ) * B4 q r F roots s ≤ (cc s : ℚ) * ((B4u N ppu cc s : ℚ) / N) :=
      mul_le_mul hcs hB4 hB40 (Nat.cast_nonneg _)
    have hY : B2 q r F roots s + B3 q r F roots s + ((roots s).card : ℚ) * B4 q r F roots s +
        ((roots s).card : ℚ) * B4 q r F roots s ≤ (Y2u N ppu cc s : ℚ) / (N : ℚ) ^ 3 := by
      unfold Y2u
      push_cast
      have e : ((B2u N ppu cc s : ℚ) * N + (B3u N ppu cc s : ℚ) +
          2 * (cc s : ℚ) * (B4u N ppu cc s : ℚ) * N * N) / (N : ℚ) ^ 3 =
          (B2u N ppu cc s : ℚ) / (N : ℚ) ^ 2 + (B3u N ppu cc s : ℚ) / (N : ℚ) ^ 3 +
            (cc s : ℚ) * ((B4u N ppu cc s : ℚ) / N) + (cc s : ℚ) * ((B4u N ppu cc s : ℚ) / N) := by
        field_simp
        ring
      rw [e]
      linarith
    have hB20 := B2_nonneg hr roots s
    have hB30 := B3_nonneg hr roots s
    have hYn : (0 : ℚ) ≤ B2 q r F roots s + B3 q r F roots s +
        ((roots s).card : ℚ) * B4 q r F roots s + ((roots s).card : ℚ) * B4 q r F roots s := by
      have : (0 : ℚ) ≤ ((roots s).card : ℚ) * B4 q r F roots s :=
        mul_nonneg (Nat.cast_nonneg _) hB40
      linarith
    by_cases h0 : Y2u N ppu cc s = 0
    · have hT : T2 N wl ppu cc M s = 0 := by unfold T2; rw [if_pos h0]
      rw [hT]
      rw [h0] at hY
      simp only [Nat.cast_zero, zero_div] at hY ⊢
      calc _ ≤ b s * 0 := mul_le_mul_of_nonneg_left hY (hb s)
        _ = 0 := by ring
    · have hpos := hok2.resolve_left h0
      have hkl := klN_le hN hw0 hF0 hwl hwu h46 hF hs
      have hklq : (0 : ℚ) < (klN N wl s : ℚ) := by exact_mod_cast hpos
      have hK : (klN N wl s : ℚ) / N ≤ q * r s + F (s + 1) := by
        rw [div_le_iff₀ hNq]; linarith
      have hinv : (q * r s + F (s + 1))⁻¹ ≤ (N : ℚ) / klN N wl s := by
        have := one_div_le_one_div_of_le (by positivity : 0 < (klN N wl s : ℚ) / N) hK
        simpa [one_div, inv_div] using this
      have hbb : b s ≤ (N : ℚ) / klN N wl s := le_trans (hble s) hinv
      have hceil := le_ceil_div (M * Y2u N ppu cc s) (N * N * klN N wl s) (by positivity)
      have hceil' : (M : ℚ) * (Y2u N ppu cc s : ℚ) ≤
          ((N : ℚ) * N * klN N wl s) * (T2 N wl ppu cc M s : ℚ) := by
        have h1 : T2 N wl ppu cc M s = (M * Y2u N ppu cc s + N * N * klN N wl s - 1) /
            (N * N * klN N wl s) := by
          unfold T2; rw [if_neg h0]
        rw [h1]
        have := (Nat.cast_le (α := ℚ)).mpr hceil
        push_cast at this ⊢
        exact this
      calc b s * (B2 q r F roots s + B3 q r F roots s + ((roots s).card : ℚ) * B4 q r F roots s +
            ((roots s).card : ℚ) * B4 q r F roots s) ≤
          ((N : ℚ) / klN N wl s) * (B2 q r F roots s + B3 q r F roots s +
            ((roots s).card : ℚ) * B4 q r F roots s + ((roots s).card : ℚ) * B4 q r F roots s) :=
            mul_le_mul_of_nonneg_right hbb hYn
        _ ≤ ((N : ℚ) / klN N wl s) * ((Y2u N ppu cc s : ℚ) / (N : ℚ) ^ 3) :=
            mul_le_mul_of_nonneg_left hY (by positivity)
        _ = (Y2u N ppu cc s : ℚ) / ((N : ℚ) ^ 2 * klN N wl s) := by field_simp
        _ ≤ (T2 N wl ppu cc M s : ℚ) / M := by
            rw [div_le_div_iff₀ (by positivity) hMq]
            nlinarith
  unfold Bsum'
  push_cast
  rw [add_div]
  exact add_le_add partA partB

end Date
section Total
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) {N : ℕ} (hN : 0 < N) {wl wu : ℕ → ℕ}
  {ppu cc : ℕ → ℕ} (path : ℕ → Site) (bit : ℕ → Bool)
  (hp : ∀ a, path (a + 1) = step (path a) (bit a))
  (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅) (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a})
  (hcc : ∀ a, (roots a).card ≤ cc a)
  (hP : ∀ a s, a ≤ s → s ≤ 46 → PiP q r F a s ≤ (PiPuN N ppu a s : ℚ) / N)
  (hw0 : ∀ t, 0 ≤ q * r t) (hF0 : ∀ t, 0 ≤ F t)
  (hwl : ∀ t, (wl t : ℚ) ≤ N * (q * r t)) (hwu : ∀ t, N * (q * r t) ≤ wu t)
  (h46 : F 46 = q * r 46) (hF : ∀ t, t < 46 → F t = (q * r t + F (t + 1)) ^ 2)

include hr hN path bit hp roots hr0 hrr hcc hP hw0 hF0 hwl hwu h46 hF in
theorem E1_total_le {a b : ℕ → ℚ} (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hale : ∀ s, a s ≤ (F s)⁻¹) (hble : ∀ s, b s ≤ (q * r s + F (s + 1))⁻¹)
    {M : ℕ} (hM : 0 < M)
    (hok1 : ∀ s, s ≤ 46 → (cc s * B1u N ppu cc s = 0 ∨ 0 < FlN N wl s))
    (hok2 : ∀ s, s ≤ 46 → (Y2u N ppu cc s = 0 ∨ 0 < klN N wl s)) :
    E1R q r F roots a b 46 ≤
      ((sumN (fun s => T1 N wl ppu cc M s + T2 N wl ppu cc M s) 47 : ℕ) : ℚ) / M := by
  refine le_trans (E1R_le' path bit hp roots hr0 hrr hr ha hb 46) ?_
  rw [sumN_cast, Finset.sum_div]
  exact Finset.sum_le_sum fun s hs =>
    date_le hr hN roots hcc hP hw0 hF0 hwl hwu h46 hF ha hb hale hble hM
      (by have := Finset.mem_range.mp hs; omega) (hok1 s (by have := Finset.mem_range.mp hs; omega))
      (hok2 s (by have := Finset.mem_range.mp hs; omega))

end Total

#print axioms date_le
#print axioms E1_total_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
