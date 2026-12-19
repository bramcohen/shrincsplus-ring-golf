import Uniform2754HighSourceOrderedEventCk1
/-!
The integer sums of the number checker and their soundness (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

All checker functions are plain structural recursions over `Nat` (`sumN`), with natural-number `Wbn`, `WlN`, `Wl9N`, `EzN`, `PBn`.
Scale `N`, `P a s = PiPuN N ppu a s`, `cc a >= |roots a|`.
* `B1u`, `B4u`, `B2u`, `massu`, `B3u` : the integer sums.
* `B1_le`, `B4_le`, `B2_le`, `massU_le`, `B3_le` : `B1 s <= B1u / N`, `B4 s <= B4u / N`, `B2 s <= B2u / N^2`, `massU j <= massu j / N`, `B3 s <= B3u / N^3` (for `s <= 46`).
Rule used: no `congr` on sums over `Site`; hypotheses `hP` (the `PiP` bound) are passed in.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumN f n + f n

theorem sumN_cast (f : ℕ → ℕ) (n : ℕ) :
    ((sumN f n : ℕ) : ℚ) = ∑ a ∈ Finset.range n, ((f a : ℕ) : ℚ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN, Nat.cast_add, ih, Finset.sum_range_succ]

def Wbn (m : ℕ) : ℕ := (2 ^ m + 2048) / 2049
def WlN (m : ℕ) : ℕ := if m ≤ 10 then 0 else Wbn m
def Wl9N (m : ℕ) : ℕ := if m ≤ 9 then 0 else Wbn m
def EzN (m : ℕ) : ℕ := if m ≤ 10 then 0 else Wbn m * 2 ^ m
def PBn (s i i' : ℕ) : ℕ :=
  if (i = i' ∧ s - (i + 1) ≤ 10) ∨ (i ≠ i' ∧ s - (i + 1) ≤ 9 ∧ s - (i' + 1) ≤ 9) then 0
  else min (Wbn (s - (i' + 1)) * 2 ^ (s - (i + 1))) (Wbn (s - (i + 1)) * 2 ^ (s - (i' + 1)))

theorem Wb_eq (m : ℕ) : Wb m = (Wbn m : ℚ) := rfl
theorem WlN_cast (m : ℕ) : (WlN m : ℚ) = Wl m := by
  unfold WlN Wl; split_ifs <;> simp [Wb_eq]
theorem Wl9N_cast (m : ℕ) : (Wl9N m : ℚ) = Wl9 m := by
  unfold Wl9N Wl9; split_ifs <;> simp [Wb_eq]
theorem EzN_cast (m : ℕ) : (EzN m : ℚ) = Ez m := by
  unfold EzN Ez; split_ifs <;> simp [Wb_eq]
theorem PBn_cast (s i i' : ℕ) : (PBn s i i' : ℚ) = PB s i i' := by
  unfold PBn PB
  split_ifs
  · simp
  · push_cast
    rfl

def B1u (N : ℕ) (ppu cc : ℕ → ℕ) (s : ℕ) : ℕ :=
  sumN (fun a => PiPuN N ppu a s * (cc a * WlN (s - a))) s
def B4u (N : ℕ) (ppu cc : ℕ → ℕ) (s : ℕ) : ℕ :=
  sumN (fun a => PiPuN N ppu a s * (cc a * Wl9N (s - a))) s
def B2u (N : ℕ) (ppu cc : ℕ → ℕ) (s : ℕ) : ℕ :=
  sumN (fun a => PiPuN N ppu a s * cc a *
    sumN (fun a' => PiPuN N ppu a' s * cc a' * PBn s (a - 1) (a' - 1)) s) s
def massu (N : ℕ) (ppu cc : ℕ → ℕ) (j : ℕ) : ℕ :=
  sumN (fun a => PiPuN N ppu a j * (cc a * 2 ^ (j - a))) j
def B3u (N : ℕ) (ppu cc : ℕ → ℕ) (s : ℕ) : ℕ :=
  sumN (fun j => PiPuN N ppu j s * PiPuN N ppu j s * (massu N ppu cc j * EzN (s - j))) (s + 1)

section Sound
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) {N : ℕ} (hN : 0 < N) {ppu cc : ℕ → ℕ}
  (roots : ℕ → Finset Site) (hcc : ∀ a, (roots a).card ≤ cc a)
  (hP : ∀ a s, a ≤ s → s ≤ 46 → PiP q r F a s ≤ (PiPuN N ppu a s : ℚ) / N)

include hr hN hcc hP in
theorem B1_le {s : ℕ} (hs : s ≤ 46) : B1 q r F roots s ≤ (B1u N ppu cc s : ℚ) / N := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  unfold B1 B1u
  rw [sumN_cast, Finset.sum_div]
  refine Finset.sum_le_sum fun a ha => ?_
  have has : a ≤ s := (Finset.mem_range.mp ha).le
  have h1 := hP a s has hs
  have hc : ((roots a).card : ℚ) ≤ cc a := by exact_mod_cast hcc a
  rw [← WlN_cast]
  push_cast
  calc PiP q r F a s * (((roots a).card : ℚ) * (WlN (s - a) : ℚ)) ≤
      ((PiPuN N ppu a s : ℚ) / N) * ((cc a : ℚ) * (WlN (s - a) : ℚ)) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by ring

include hr hN hcc hP in
theorem B4_le {s : ℕ} (hs : s ≤ 46) : B4 q r F roots s ≤ (B4u N ppu cc s : ℚ) / N := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  unfold B4 B4u
  rw [sumN_cast, Finset.sum_div]
  refine Finset.sum_le_sum fun a ha => ?_
  have has : a ≤ s := (Finset.mem_range.mp ha).le
  have h1 := hP a s has hs
  have hc : ((roots a).card : ℚ) ≤ cc a := by exact_mod_cast hcc a
  rw [← Wl9N_cast]
  push_cast
  calc PiP q r F a s * (((roots a).card : ℚ) * (Wl9N (s - a) : ℚ)) ≤
      ((PiPuN N ppu a s : ℚ) / N) * ((cc a : ℚ) * (Wl9N (s - a) : ℚ)) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by ring

include hr hN hcc hP in
theorem B2_le {s : ℕ} (hs : s ≤ 46) : B2 q r F roots s ≤ (B2u N ppu cc s : ℚ) / N ^ 2 := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  unfold B2 B2u
  rw [sumN_cast, Finset.sum_div]
  refine Finset.sum_le_sum fun a ha => ?_
  have has : a ≤ s := (Finset.mem_range.mp ha).le
  have h1 := hP a s has hs
  have hc : ((roots a).card : ℚ) ≤ cc a := by exact_mod_cast hcc a
  have inner : ∑ a' ∈ Finset.range s, PiP q r F a' s * (((roots a').card : ℚ) * PB s (a - 1) (a' - 1)) ≤
      (sumN (fun a' => PiPuN N ppu a' s * cc a' * PBn s (a - 1) (a' - 1)) s : ℚ) / N := by
    rw [sumN_cast, Finset.sum_div]
    refine Finset.sum_le_sum fun a' ha' => ?_
    have has' : a' ≤ s := (Finset.mem_range.mp ha').le
    have h2 := hP a' s has' hs
    have hc' : ((roots a').card : ℚ) ≤ cc a' := by exact_mod_cast hcc a'
    rw [← PBn_cast]
    push_cast
    calc PiP q r F a' s * (((roots a').card : ℚ) * (PBn s (a - 1) (a' - 1) : ℚ)) ≤
        ((PiPuN N ppu a' s : ℚ) / N) * ((cc a' : ℚ) * (PBn s (a - 1) (a' - 1) : ℚ)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by ring
  have hI0 : 0 ≤ ∑ a' ∈ Finset.range s, PiP q r F a' s * (((roots a').card : ℚ) * PB s (a - 1) (a' - 1)) :=
    Finset.sum_nonneg fun a' _ => mul_nonneg (PiP_nonneg hr a' s)
      (mul_nonneg (Nat.cast_nonneg _) (PB_nonneg _ _ _))
  push_cast
  calc PiP q r F a s * (((roots a).card : ℚ) * ∑ a' ∈ Finset.range s,
        PiP q r F a' s * (((roots a').card : ℚ) * PB s (a - 1) (a' - 1))) ≤
      ((PiPuN N ppu a s : ℚ) / N) * ((cc a : ℚ) *
        ((sumN (fun a' => PiPuN N ppu a' s * cc a' * PBn s (a - 1) (a' - 1)) s : ℚ) / N)) :=
        mul_le_mul h1 (mul_le_mul hc inner hI0 (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) hI0) (by positivity)
    _ = _ := by rw [sumN_cast]; ring

include hr hN hcc hP in
theorem massU_le {j : ℕ} (hj : j ≤ 46) : massU q r F roots j ≤ (massu N ppu cc j : ℚ) / N := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  unfold massU massu
  rw [sumN_cast, Finset.sum_div]
  refine Finset.sum_le_sum fun a ha => ?_
  have has : a ≤ j := (Finset.mem_range.mp ha).le
  have h1 := hP a j has hj
  have hc : ((roots a).card : ℚ) ≤ cc a := by exact_mod_cast hcc a
  push_cast
  calc PiP q r F a j * (((roots a).card : ℚ) * 2 ^ (j - a)) ≤
      ((PiPuN N ppu a j : ℚ) / N) * ((cc a : ℚ) * 2 ^ (j - a)) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right hc (by positivity))
          (by positivity) (by positivity)
    _ = _ := by ring

include hr hN hcc hP in
theorem massU_nonneg (j : ℕ) : 0 ≤ massU q r F roots j :=
  Finset.sum_nonneg fun a _ => mul_nonneg (PiP_nonneg hr a j)
    (mul_nonneg (Nat.cast_nonneg _) (by positivity))

include hr hN hcc hP in
theorem B3_le {s : ℕ} (hs : s ≤ 46) : B3 q r F roots s ≤ (B3u N ppu cc s : ℚ) / N ^ 3 := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  unfold B3 B3u
  rw [sumN_cast, Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjs : j ≤ s := by have := Finset.mem_range.mp hj; omega
  have h1 := hP j s hjs hs
  have h2 := massU_le hr hN roots hcc hP (j := j) (by omega)
  have hm0 := massU_nonneg hr hN roots hcc hP j
  have hE : (0 : ℚ) ≤ Ez (s - j) := Ez_nonneg _
  have hp0 := PiP_nonneg hr j s
  push_cast
  rw [EzN_cast]
  calc PiP q r F j s ^ 2 * (massU q r F roots j * Ez (s - j)) ≤
      ((PiPuN N ppu j s : ℚ) / N) ^ 2 * (((massu N ppu cc j : ℚ) / N) * Ez (s - j)) :=
        mul_le_mul (pow_le_pow_left₀ hp0 h1 2) (mul_le_mul_of_nonneg_right h2 hE)
          (mul_nonneg hm0 hE) (by positivity)
    _ = _ := by field_simp

end Sound

#print axioms B1_le
#print axioms B2_le
#print axioms B3_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
