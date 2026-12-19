import Uniform2754HighSourceOrderedEventBsumRef
/-!
Rounded sequences for the number checker (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

Scale `N > 0`; `wl t <= N * (q r t) <= wu t` natural numbers.
* `FlK`, `FuK` (index `k` = date `46 - k`), `FlN t = FlK (46 - t)`, `FuN t = FuK (46 - t)`: floor / ceiling rounded sequences of `F_t = (w_t + F_(t+1))^2`.
* `Fseq_sound` : `FlN t <= N * F t <= FuN t` for `t <= 46`.
* `ppuN`, `pp_le_ppuN` : `pp t <= ppuN t / N` (`t < 46`).
* `PiPuA`, `PiPuN`, `PiP_le_PiPuN` : `PiP a s <= PiPuN a s / N` (`a <= s <= 46`).
Rules used: only natural-number division lemmas and monotonicity, no `omega` on mod 2049.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem le_ceil_div (a d : ℕ) (hd : 0 < d) : a ≤ d * ((a + d - 1) / d) := by
  have h := Nat.lt_mul_div_succ (a + d - 1) hd
  have e : d * ((a + d - 1) / d + 1) = d * ((a + d - 1) / d) + d := by ring
  omega

def FlK (N : ℕ) (wl : ℕ → ℕ) : ℕ → ℕ
  | 0 => wl 46
  | k + 1 => (wl (45 - k) + FlK N wl k) ^ 2 / N

def FuK (N : ℕ) (wu : ℕ → ℕ) : ℕ → ℕ
  | 0 => wu 46
  | k + 1 => ((wu (45 - k) + FuK N wu k) ^ 2 + N - 1) / N

def FlN (N : ℕ) (wl : ℕ → ℕ) (t : ℕ) : ℕ := FlK N wl (46 - t)
def FuN (N : ℕ) (wu : ℕ → ℕ) (t : ℕ) : ℕ := FuK N wu (46 - t)

theorem FuK_ge (N : ℕ) (wu : ℕ → ℕ) (hN : 0 < N) (k : ℕ) :
    ((wu (45 - k) + FuK N wu k) ^ 2 : ℕ) ≤ N * FuK N wu (k + 1) := le_ceil_div _ N hN

theorem Fseq_sound {q : ℚ} {r F : ℕ → ℚ} {N : ℕ} {wl wu : ℕ → ℕ} (hN : 0 < N)
    (hw0 : ∀ t, 0 ≤ q * r t) (hF0 : ∀ t, 0 ≤ F t)
    (hwl : ∀ t, (wl t : ℚ) ≤ N * (q * r t)) (hwu : ∀ t, N * (q * r t) ≤ wu t)
    (h46 : F 46 = q * r 46) (hF : ∀ t, t < 46 → F t = (q * r t + F (t + 1)) ^ 2) :
    ∀ k, k ≤ 46 → (FlK N wl k : ℚ) ≤ N * F (46 - k) ∧ N * F (46 - k) ≤ FuK N wu k := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _
    simp only [FlK, FuK, Nat.sub_zero, h46]
    exact ⟨hwl 46, hwu 46⟩
  | succ k ih =>
    intro hk
    obtain ⟨l1, u1⟩ := ih (by omega)
    have ht : 46 - (k + 1) < 46 := by omega
    have e1 : 46 - (k + 1) + 1 = 46 - k := by omega
    have e2 : 46 - (k + 1) = 45 - k := by omega
    have hFt := hF (46 - (k + 1)) ht
    rw [e1] at hFt
    rw [e2] at hFt ⊢
    have hl := hwl (45 - k)
    have hu := hwu (45 - k)
    have hw := hw0 (45 - k)
    have hFk := hF0 (46 - k)
    have hl0 : (0 : ℚ) ≤ (wl (45 - k) : ℚ) + (FlK N wl k : ℚ) := by positivity
    have hNF : (N : ℚ) * F (45 - k) =
        ((N : ℚ) * (q * r (45 - k)) + (N : ℚ) * F (46 - k)) ^ 2 / N := by
      rw [hFt]
      field_simp
    constructor
    · have h1 : ((FlK N wl (k + 1) : ℕ) : ℚ) ≤ ((wl (45 - k) : ℚ) + (FlK N wl k : ℚ)) ^ 2 / N := by
        have : FlK N wl (k + 1) = (wl (45 - k) + FlK N wl k) ^ 2 / N := rfl
        rw [this]
        have := Nat.cast_div_le (α := ℚ) (m := (wl (45 - k) + FlK N wl k) ^ 2) (n := N)
        push_cast at this
        exact this
      refine le_trans h1 ?_
      rw [hNF]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hl0 (by linarith) 2) hNq.le
    · rw [hNF]
      have h0 : (0 : ℚ) ≤ (N : ℚ) * (q * r (45 - k)) + (N : ℚ) * F (46 - k) := by positivity
      have h2 : ((N : ℚ) * (q * r (45 - k)) + (N : ℚ) * F (46 - k)) ^ 2 ≤
          ((wu (45 - k) : ℚ) + (FuK N wu k : ℚ)) ^ 2 :=
        pow_le_pow_left₀ h0 (by linarith) 2
      have h3 : (((wu (45 - k) + FuK N wu k) ^ 2 : ℕ) : ℚ) ≤ (N : ℚ) * (FuK N wu (k + 1) : ℚ) := by
        exact_mod_cast FuK_ge N wu hN k
      push_cast at h3
      rw [div_le_iff₀ hNq]
      linarith

theorem FlN_le {q : ℚ} {r F : ℕ → ℚ} {N : ℕ} {wl wu : ℕ → ℕ} (hN : 0 < N)
    (hw0 : ∀ t, 0 ≤ q * r t) (hF0 : ∀ t, 0 ≤ F t)
    (hwl : ∀ t, (wl t : ℚ) ≤ N * (q * r t)) (hwu : ∀ t, N * (q * r t) ≤ wu t)
    (h46 : F 46 = q * r 46) (hF : ∀ t, t < 46 → F t = (q * r t + F (t + 1)) ^ 2)
    {t : ℕ} (ht : t ≤ 46) :
    (FlN N wl t : ℚ) ≤ N * F t ∧ N * F t ≤ FuN N wu t := by
  have := Fseq_sound hN hw0 hF0 hwl hwu h46 hF (46 - t) (by omega)
  rw [Nat.sub_sub_self ht] at this
  exact this

/-- The upper rounding of `pp t = F (t+1) / (w_t + F (t+1))`, scaled by `N`. -/
def ppuN (N : ℕ) (wl wu : ℕ → ℕ) (t : ℕ) : ℕ :=
  if FuN N wu (t + 1) = 0 then 0
  else (N * FuN N wu (t + 1) + (wl t + FuN N wu (t + 1)) - 1) / (wl t + FuN N wu (t + 1))

theorem pp_le_ppuN {q : ℚ} {r F : ℕ → ℚ} {N : ℕ} {wl wu : ℕ → ℕ} (hN : 0 < N)
    (hw0 : ∀ t, 0 ≤ q * r t) (hF0 : ∀ t, 0 ≤ F t)
    (hwl : ∀ t, (wl t : ℚ) ≤ N * (q * r t)) (hwu : ∀ t, N * (q * r t) ≤ wu t)
    (h46 : F 46 = q * r 46) (hF : ∀ t, t < 46 → F t = (q * r t + F (t + 1)) ^ 2)
    {t : ℕ} (ht : t < 46) :
    pp q r F t ≤ (ppuN N wl wu t : ℚ) / N := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hb := (FlN_le hN hw0 hF0 hwl hwu h46 hF (t := t + 1) (by omega)).2
  have hl := hwl t
  have hw := hw0 t
  have hF1 := hF0 (t + 1)
  unfold ppuN
  by_cases h0 : FuN N wu (t + 1) = 0
  · rw [if_pos h0]
    rw [h0] at hb
    have : F (t + 1) = 0 := by
      have : (N : ℚ) * F (t + 1) ≤ 0 := by exact_mod_cast hb
      nlinarith
    unfold pp
    rw [this]
    simp
  · rw [if_neg h0]
    have hFu : (0 : ℚ) < (FuN N wu (t + 1) : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hd : 0 < wl t + FuN N wu (t + 1) := by omega
    have hdq : (0 : ℚ) < (wl t : ℚ) + (FuN N wu (t + 1) : ℚ) := by positivity
    have hc := le_ceil_div (N * FuN N wu (t + 1)) _ hd
    have hc' : (N : ℚ) * (FuN N wu (t + 1) : ℚ) ≤
        ((wl t : ℚ) + (FuN N wu (t + 1) : ℚ)) *
          (((N * FuN N wu (t + 1) + (wl t + FuN N wu (t + 1)) - 1) /
            (wl t + FuN N wu (t + 1)) : ℕ) : ℚ) := by
      have := (Nat.cast_le (α := ℚ)).mpr hc
      push_cast at this
      exact this
    have step1 : pp q r F t ≤ (FuN N wu (t + 1) : ℚ) / ((wl t : ℚ) + (FuN N wu (t + 1) : ℚ)) := by
      unfold pp
      by_cases hz : q * r t + F (t + 1) = 0
      · rw [hz, div_zero]
        positivity
      · have hpos : 0 < q * r t + F (t + 1) := lt_of_le_of_ne (by linarith) (Ne.symm hz)
        rw [div_le_div_iff₀ hpos hdq]
        have a1 : F (t + 1) * (wl t : ℚ) ≤ F (t + 1) * (N * (q * r t)) :=
          mul_le_mul_of_nonneg_left hl hF1
        have a2 : ((N : ℚ) * F (t + 1)) * (q * r t) ≤ (FuN N wu (t + 1) : ℚ) * (q * r t) :=
          mul_le_mul_of_nonneg_right hb hw
        nlinarith
    refine le_trans step1 ?_
    rw [div_le_div_iff₀ hdq hNq]
    linarith

def PiPuA (N : ℕ) (ppu : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => N
  | k + 1 => (PiPuA N ppu a k * ppu (a + k) + N - 1) / N

def PiPuN (N : ℕ) (ppu : ℕ → ℕ) (a s : ℕ) : ℕ := PiPuA N ppu a (s - a)

theorem PiP_le_PiPuA {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) {N : ℕ} {ppu : ℕ → ℕ}
    (hN : 0 < N) (hpp : ∀ t, t < 46 → pp q r F t ≤ (ppu t : ℚ) / N) (a : ℕ) :
    ∀ k, a + k ≤ 46 → PiP q r F a (a + k) ≤ (PiPuA N ppu a k : ℚ) / N := by
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _
    simp [PiP, PiPuA, hNq.ne']
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := hpp (a + k) (by omega)
    rw [show a + (k + 1) = (a + k) + 1 by ring, PiP_succ q r F (Nat.le_add_right a k)]
    have hP := PiP_nonneg hr a (a + k)
    have hq := hr.hpp (a + k)
    have h3 : PiP q r F a (a + k) * pp q r F (a + k) ≤
        ((PiPuA N ppu a k : ℚ) / N) * ((ppu (a + k) : ℚ) / N) :=
      mul_le_mul h1 h2 hq (by positivity)
    refine le_trans h3 ?_
    have hc := le_ceil_div (PiPuA N ppu a k * ppu (a + k)) N hN
    have hc' : (PiPuA N ppu a k : ℚ) * (ppu (a + k) : ℚ) ≤
        (N : ℚ) * (((PiPuA N ppu a k * ppu (a + k) + N - 1) / N : ℕ) : ℚ) := by
      have := (Nat.cast_le (α := ℚ)).mpr hc
      push_cast at this
      exact this
    have e : PiPuA N ppu a (k + 1) = (PiPuA N ppu a k * ppu (a + k) + N - 1) / N := rfl
    rw [e]
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hNq]
    nlinarith

theorem PiP_le_PiPuN {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) {N : ℕ} {ppu : ℕ → ℕ}
    (hN : 0 < N) (hpp : ∀ t, t < 46 → pp q r F t ≤ (ppu t : ℚ) / N) {a s : ℕ}
    (has : a ≤ s) (hs : s ≤ 46) : PiP q r F a s ≤ (PiPuN N ppu a s : ℚ) / N := by
  have := PiP_le_PiPuA hr hN hpp a (s - a) (by omega)
  rw [show a + (s - a) = s by omega] at this
  exact this

#print axioms Fseq_sound
#print axioms pp_le_ppuN
#print axioms PiP_le_PiPuN
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
