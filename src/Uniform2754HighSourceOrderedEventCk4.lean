import Uniform2754HighSourceOrderedEventCk3
/-!
The row instances of the number checker (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

A row is `(u, q, z)`: width `u`, `q` copies, `z = true` for the model's `frate` (zero while `u 2^t <= 1024`), `z = false` for the wide rate.
* `rowR u z t = frate u t` (`z = true`) or `ceil (u 2^t / 2049) / (u 2^t)` (`z = false`); `rowWl`, `rowWu` the floor / ceiling of `N q rowR`.
* `Frow` : the exact sequence `F_46 = w_46`, `F_t = (w_t + F_(t+1))^2`, and `1/4` after the horizon.
* `okRow N M u q z` : the natural-number checks (denominators positive wherever the numerators are, and `sum (T1 + T2) <= M / 1000`), decidable.
* `E1_row_le` : under `okRow`, `E1R <= 1/1000` for any roots with `roots 0 = empty`, `roots (a+1) <= {rt a}`, `|roots a| <= 1` for `1 <= a <= 45` and `0` otherwise, with the weights `a_s = max (F_s^-1 - 1) 0`, `b_s = max (kappa_s^-1 - 1) 0`.
* the eight instances `okRow (2^400) (2^200) u q z` by `decide +kernel`.
Rule used: natural-number checks only by kernel decision, no `native_decide`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def ccf (a : ℕ) : ℕ := if 1 ≤ a ∧ a ≤ 45 then 1 else 0

def isZero (u : ℕ) (z : Bool) (t : ℕ) : Bool := z && Nat.ble (u * 2 ^ t) 1024
def cnt (u t : ℕ) : ℕ := (u * 2 ^ t + 2048) / 2049

def rowR (u : ℕ) (z : Bool) (t : ℕ) : ℚ :=
  if isZero u z t = true then 0 else (cnt u t : ℚ) / ((u * 2 ^ t : ℕ) : ℚ)

def rowWl (N u q : ℕ) (z : Bool) (t : ℕ) : ℕ :=
  if isZero u z t = true then 0 else N * (q * cnt u t) / (u * 2 ^ t)

def rowWu (N u q : ℕ) (z : Bool) (t : ℕ) : ℕ :=
  if isZero u z t = true then 0 else (N * (q * cnt u t) + u * 2 ^ t - 1) / (u * 2 ^ t)

theorem rowR_nonneg (u : ℕ) (z : Bool) (t : ℕ) : 0 ≤ rowR u z t := by
  unfold rowR; split_ifs <;> positivity

theorem rowWl_le {N u q : ℕ} (z : Bool) (t : ℕ) (hu : 0 < u) :
    (rowWl N u q z t : ℚ) ≤ N * ((q : ℚ) * rowR u z t) := by
  unfold rowWl rowR
  split_ifs
  · simp
  · have h := Nat.cast_div_le (α := ℚ) (m := N * (q * cnt u t)) (n := u * 2 ^ t)
    push_cast at h ⊢
    calc _ ≤ _ := h
      _ = _ := by ring

theorem rowWu_ge {N u q : ℕ} (z : Bool) (t : ℕ) (hu : 0 < u) :
    N * ((q : ℚ) * rowR u z t) ≤ (rowWu N u q z t : ℚ) := by
  unfold rowWu rowR
  split_ifs
  · simp
  · have hL : 0 < u * 2 ^ t := by positivity
    have hc := le_ceil_div (N * (q * cnt u t)) (u * 2 ^ t) hL
    have hc' : ((N : ℚ) * ((q : ℚ) * (cnt u t : ℚ))) ≤
        ((u : ℚ) * 2 ^ t) * (((N * (q * cnt u t) + u * 2 ^ t - 1) / (u * 2 ^ t) : ℕ) : ℚ) := by
      have := (Nat.cast_le (α := ℚ)).mpr hc
      push_cast at this
      exact this
    have hLq : (0 : ℚ) < (u : ℚ) * 2 ^ t := by positivity
    push_cast
    rw [show (N : ℚ) * ((q : ℚ) * ((cnt u t : ℚ) / ((u : ℚ) * 2 ^ t))) =
      ((N : ℚ) * ((q : ℚ) * (cnt u t : ℚ))) / ((u : ℚ) * 2 ^ t) by ring, div_le_iff₀ hLq]
    linarith

def Fk (w : ℕ → ℚ) : ℕ → ℚ
  | 0 => w 46
  | k + 1 => (w (45 - k) + Fk w k) ^ 2

def Frow (w : ℕ → ℚ) (t : ℕ) : ℚ := if t ≤ 46 then Fk w (46 - t) else 1 / 4

theorem Frow_46 (w : ℕ → ℚ) : Frow w 46 = w 46 := by simp [Frow, Fk]

theorem Frow_rec (w : ℕ → ℚ) {t : ℕ} (ht : t < 46) :
    Frow w t = (w t + Frow w (t + 1)) ^ 2 := by
  unfold Frow
  rw [if_pos (by omega), if_pos (by omega)]
  have e : 46 - t = (45 - t) + 1 := by omega
  have e2 : 46 - (t + 1) = 45 - t := by omega
  have e3 : 45 - (45 - t) = t := by omega
  rw [e, Fk, e3, e2]

theorem Frow_big (w : ℕ → ℚ) {t : ℕ} (ht : 46 < t) : Frow w t = 1 / 4 := by
  unfold Frow; rw [if_neg (by omega)]

theorem Frow_pos (w : ℕ → ℚ) (hw0 : ∀ t, 0 ≤ w t) (h46 : 0 < w 46) : ∀ t, 0 < Frow w t := by
  have hk : ∀ k, 0 < Fk w k := by
    intro k
    induction k with
    | zero => exact h46
    | succ k ih => exact pow_pos (add_pos_of_nonneg_of_pos (hw0 _) ih) 2
  intro t
  unfold Frow
  split_ifs
  · exact hk _
  · norm_num

theorem ratesOK_row (w : ℕ → ℚ) (q : ℚ) (r : ℕ → ℚ) (hw : ∀ t, w t = q * r t)
    (hw0 : ∀ t, 0 ≤ w t) (h46 : 0 < w 46) : RatesOK q r (Frow w) := by
  have hp := Frow_pos w hw0 h46
  refine ⟨fun t => by rw [← hw]; exact hw0 t, fun t => (hp t).le, fun t => ?_⟩
  have := hp (t + 1)
  have h0 := hw0 t
  rw [← hw]
  exact (add_pos_of_nonneg_of_pos h0 this).ne'

def okRow (N M u q : ℕ) (z : Bool) : Prop :=
  (∀ s, s < 47 → (ccf s * B1u N (ppuN N (rowWl N u q z) (rowWu N u q z)) ccf s = 0 ∨
      0 < FlN N (rowWl N u q z) s)) ∧
  (∀ s, s < 47 → (Y2u N (ppuN N (rowWl N u q z) (rowWu N u q z)) ccf s = 0 ∨
      0 < klN N (rowWl N u q z) s)) ∧
  sumN (fun s => T1 N (rowWl N u q z) (ppuN N (rowWl N u q z) (rowWu N u q z)) ccf M s +
      T2 N (rowWl N u q z) (ppuN N (rowWl N u q z) (rowWu N u q z)) ccf M s) 47 * 1000 ≤ M

instance okRow_dec (N M u q : ℕ) (z : Bool) : Decidable (okRow N M u q z) := by
  unfold okRow; infer_instance

theorem E1_row_le {N M u q : ℕ} {z : Bool} (hN : 0 < N) (hM : 0 < M) (hu : 0 < u) (hq : 0 < q)
    (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ a, path (a + 1) = step (path a) (bit a))
    (roots : ℕ → Finset Site) (hr0 : roots 0 = ∅) (hrr : ∀ a, roots (a + 1) ⊆ {rt path bit a})
    (hcc : ∀ a, (roots a).card ≤ ccf a) (hok : okRow N M u q z) :
    E1R (q : ℚ) (rowR u z) (Frow (fun t => (q : ℚ) * rowR u z t)) roots
      (fun s => max ((Frow (fun t => (q : ℚ) * rowR u z t) s)⁻¹ - 1) 0)
      (fun s => max (((q : ℚ) * rowR u z s + Frow (fun t => (q : ℚ) * rowR u z t) (s + 1))⁻¹ - 1) 0)
      46 ≤ 1 / 1000 := by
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
  have hwl : ∀ t, ((rowWl N u q z t : ℕ) : ℚ) ≤ N * ((q : ℚ) * rowR u z t) :=
    fun t => rowWl_le z t hu
  have hwu : ∀ t, (N : ℚ) * ((q : ℚ) * rowR u z t) ≤ (rowWu N u q z t : ℚ) :=
    fun t => rowWu_ge z t hu
  have h46 : Frow w 46 = (q : ℚ) * rowR u z 46 := Frow_46 w
  have hF : ∀ t, t < 46 → Frow w t = ((q : ℚ) * rowR u z t + Frow w (t + 1)) ^ 2 :=
    fun t ht => Frow_rec w ht
  have hpp : ∀ t, t < 46 → pp (q : ℚ) (rowR u z) (Frow w) t ≤
      (ppuN N (rowWl N u q z) (rowWu N u q z) t : ℚ) / N :=
    fun t ht => pp_le_ppuN hN hw0 hF0 hwl hwu h46 hF ht
  have hP : ∀ a s, a ≤ s → s ≤ 46 → PiP (q : ℚ) (rowR u z) (Frow w) a s ≤
      (PiPuN N (ppuN N (rowWl N u q z) (rowWu N u q z)) a s : ℚ) / N :=
    fun a s has hs => PiP_le_PiPuN hr hN hpp has hs
  obtain ⟨hok1, hok2, hsum⟩ := hok
  have hmain := E1_total_le (q := (q : ℚ)) (r := rowR u z) (F := Frow w) hr hN
    (wl := rowWl N u q z) (wu := rowWu N u q z)
    (ppu := ppuN N (rowWl N u q z) (rowWu N u q z)) (cc := ccf) path bit hp roots hr0 hrr hcc hP
    hw0 hF0 hwl hwu h46 hF
    (a := fun s => max ((Frow w s)⁻¹ - 1) 0)
    (b := fun s => max (((q : ℚ) * rowR u z s + Frow w (s + 1))⁻¹ - 1) 0)
    (fun s => le_max_right _ _) (fun s => le_max_right _ _)
    (fun s => max_le (by linarith [inv_nonneg.mpr (hF0 s)]) (inv_nonneg.mpr (hF0 s)))
    (fun s => by
      have h0 : 0 ≤ ((q : ℚ) * rowR u z s + Frow w (s + 1))⁻¹ :=
        inv_nonneg.mpr (add_nonneg (hw0 s) (hF0 _))
      exact max_le (by linarith) h0)
    hM (fun s hs => hok1 s (by omega)) (fun s hs => hok2 s (by omega))
  refine le_trans hmain ?_
  rw [div_le_div_iff₀ (by exact_mod_cast hM) (by norm_num)]
  have : ((sumN (fun s => T1 N (rowWl N u q z) (ppuN N (rowWl N u q z) (rowWu N u q z)) ccf M s +
      T2 N (rowWl N u q z) (ppuN N (rowWl N u q z) (rowWu N u q z)) ccf M s) 47 * 1000 : ℕ) : ℚ) ≤ M := by
    exact_mod_cast hsum
  push_cast at this
  linarith

theorem okRow_u64_q29_frate : okRow (2 ^ 400) (2 ^ 200) 64 29 true := by decide +kernel
theorem okRow_u64_q29_wide : okRow (2 ^ 400) (2 ^ 200) 64 29 false := by decide +kernel
theorem okRow_u64_q1_frate : okRow (2 ^ 400) (2 ^ 200) 64 1 true := by decide +kernel
theorem okRow_u64_q1_wide : okRow (2 ^ 400) (2 ^ 200) 64 1 false := by decide +kernel
theorem okRow_u16_q29_frate : okRow (2 ^ 400) (2 ^ 200) 16 29 true := by decide +kernel
theorem okRow_u16_q29_wide : okRow (2 ^ 400) (2 ^ 200) 16 29 false := by decide +kernel
theorem okRow_u16_q1_frate : okRow (2 ^ 400) (2 ^ 200) 16 1 true := by decide +kernel
theorem okRow_u16_q1_wide : okRow (2 ^ 400) (2 ^ 200) 16 1 false := by decide +kernel

#print axioms E1_row_le
#print axioms okRow_u16_q29_frate
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
