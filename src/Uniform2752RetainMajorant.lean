import JoinedAgeGate
import Alias29Radix
import Uniform2754LightCost
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Low-State Retain Majorant (`BitTag4D`) and `Tagless4D` Soundness

This module formalizes the tag-coarsening hierarchy for the `q = 6..28` natural
terminal walk (`Retain` / `dutyPrice`) studied in `docs/reduction/RetainTMajorant.md`,
built strictly on the 4-module lightweight Init/Radix layer (`JoinedAgeGate`, `Alias29Radix`,
`Uniform2754LightCost`) so CI `lean-smoke` compiles and checks it in seconds:

1. **`BitTag4D` (`BitState`)**: replaces each 2-bit age-bucket tag `tx, ty, tz ∈ {0, 1, 2, 3}`
   by a single presence bit `(bx, by_, bz) ∈ Bool³` (`0` vs `2`, cutting the tag state
   space `8×` from `4³ = 64` to `2³ = 8`). Unlike `Age1Bit` (which keeps a bit on `tx`
   only and inflates `tx = 0` to `ty' = 2` on the next step), `BitState.step` commutes
   **exactly** with `fullStep`, propagating zero tags across all three age shifts
   `tx → ty → tz` and reducing `Tagless4D`'s `8.18×–20.40×` overshoot down to
   `1.528× → 1.385×` across `q = 6..15`.
2. **Incoming Polynomial Monotonicity (Lemma 4.1)**: for every `ValidTags w` and every
   packed degree `r : ℕ`, `JoinedAge.Gate.word` (proven equal to `RefinedGate.capCode`
   unpacking in `JoinedAgeGateEq.word_eq`) satisfies
   `word(w) ≤ word(bitLift w) ≤ word(taglessLift w)` across the window-dependent radices
   `JoinedAge.Gate.base`.
3. **Terminal Budget & Flag-Menu Monotonicity (Lemma 4.2)**: `budget (eraseThree t)`
   and the 6-bit terminal `legalWindowFlags` `Finset.sup` menu grow monotonically along
   `w → bitLift w → taglessLift w`.
4. **Multi-Step Backward Walk Sandwich (Theorem 4.3)**: over `Uniform2754.LightCost.costN`,
   for every `m`-step backward walk from any `ValidTags` window,
   `trueWalk m b hb w ≤ bitWalk m b hb (BitState.ofWindow w) ≤ taglessWalk m b hb (Counter4D.ofWindow w)`.
-/
set_option autoImplicit false

namespace Uniform2752.RetainMajorant

open Finset Polynomial
open _root_.Alias29.Radix
open _root_.Uniform2754.LightCost

/-! ## 1. Window Step, Tag Coarsenings, Exact 1-Bit Shift Homomorphism, and `Age1Bit` Obstruction -/

/-- Lightweight 7-tuple window `(k, x, y, z, tx, ty, tz)` matching `Paired.Window` field-for-field. -/
structure Window where
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  tx : ℕ
  ty : ℕ
  tz : ℕ
deriving DecidableEq, Repr

/-- Exact transition rule of `Paired.Duty.fullStep` (`Uniform2754SmallDueWindow.lean`). -/
def fullStep (w : Window) (q a i hit : ℕ) : Window :=
  let rem := min w.y (q - w.x - a)
  ⟨i, a - i, w.x, rem, hit, w.tx, if rem = 0 then 0 else w.ty⟩

/-- Exact tag erasure of `Paired.Duty.eraseThree` (`Uniform2754ChainRadiusProofTag.lean`). -/
def eraseThree (t : ℕ) : ℕ :=
  if t = 3 then 2 else t

/-- Exact badge cap of `Paired.budget` (`Alias29ContactsPairWindow.lean`). -/
def budget (t : ℕ) : ℕ :=
  if t = 0 then 1 else if t = 1 then 2 else 4

/-- Reachable tag invariant for windows along `fullStep`. -/
def ValidTags (w : Window) : Prop :=
  (w.x = 0 → w.tx = 0) ∧
  (w.y = 0 → w.ty = 0) ∧
  (w.z = 0 → w.tz = 0) ∧
  w.tx < 4 ∧ w.ty < 4 ∧ w.tz < 4

/-- `1`-bit tag coarsening: preserves `t = 0` (`badge ≤ 1` everywhere in the bucket)
and saturates any nonzero tag `t ∈ {1, 2, 3}` to `2` (`(4, 2, 1, …)`). -/
def bitTag (a t : ℕ) : ℕ :=
  if a = 0 ∨ t = 0 then 0 else 2

/-- `0`-bit (`Tagless4D`) tag coarsening: saturates every nonempty bucket to tag `2`. -/
def maxTag (a : ℕ) : ℕ :=
  if a = 0 then 0 else 2

/-- Window image of `BitTag4D`. -/
def bitLift (w : Window) : Window :=
  ⟨w.k, w.x, w.y, w.z, bitTag w.x w.tx, bitTag w.y w.ty, bitTag w.z w.tz⟩

/-- Window image of `Tagless4D` (`ι(π(w))` in `RetainTMajorant.md`). -/
def taglessLift (w : Window) : Window :=
  ⟨w.k, w.x, w.y, w.z, maxTag w.x, maxTag w.y, maxTag w.z⟩

/-- Window image of the `Age1Bit` candidate (1 bit on `tx` only, saturating `ty, tz`). -/
def age1Lift (w : Window) : Window :=
  ⟨w.k, w.x, w.y, w.z, bitTag w.x w.tx, maxTag w.y, maxTag w.z⟩

/-- Compact 1-bit-per-age state `(k, x, y, z, bx, by_, bz)` (`8` tag states vs `64`). -/
structure BitState where
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  bx : Bool
  by_ : Bool
  bz : Bool
deriving DecidableEq, Repr

/-- Compact 0-bit (`Tagless4D`) counter state `(k, x, y, z)`. -/
structure Counter4D where
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
deriving DecidableEq, Repr

def BitState.toWindow (st : BitState) : Window :=
  ⟨st.k, st.x, st.y, st.z,
    if st.x = 0 ∨ !st.bx then 0 else 2,
    if st.y = 0 ∨ !st.by_ then 0 else 2,
    if st.z = 0 ∨ !st.bz then 0 else 2⟩

def BitState.ofWindow (w : Window) : BitState :=
  ⟨w.k, w.x, w.y, w.z,
    decide (w.x ≠ 0 ∧ w.tx ≠ 0),
    decide (w.y ≠ 0 ∧ w.ty ≠ 0),
    decide (w.z ≠ 0 ∧ w.tz ≠ 0)⟩

def BitState.step (st : BitState) (q a s hit : ℕ) : BitState :=
  let rem := min st.y (q - st.x - a)
  ⟨s, a - s, st.x, rem,
    decide (a - s ≠ 0 ∧ hit ≠ 0),
    st.bx,
    decide (rem ≠ 0 ∧ st.by_)⟩

def Counter4D.toWindow (c : Counter4D) : Window :=
  ⟨c.k, c.x, c.y, c.z, maxTag c.x, maxTag c.y, maxTag c.z⟩

def Counter4D.ofWindow (w : Window) : Counter4D :=
  ⟨w.k, w.x, w.y, w.z⟩

def Counter4D.step (c : Counter4D) (q a s : ℕ) : Counter4D :=
  ⟨s, a - s, c.x, min c.y (q - c.x - a)⟩

def BitState.toCounter4D (st : BitState) : Counter4D :=
  ⟨st.k, st.x, st.y, st.z⟩

private theorem bitState_field (a t : ℕ) :
    (if a = 0 ∨ !decide (a ≠ 0 ∧ t ≠ 0) then 0 else 2) = bitTag a t := by
  unfold bitTag
  by_cases ha : a = 0 <;> by_cases ht : t = 0 <;> simp [ha, ht]

theorem ofWindow_toWindow (w : Window) :
    (BitState.ofWindow w).toWindow = bitLift w := by
  dsimp only [BitState.ofWindow, BitState.toWindow, bitLift]
  rw [bitState_field, bitState_field, bitState_field]

theorem counter_ofWindow_toWindow (w : Window) :
    (Counter4D.ofWindow w).toWindow = taglessLift w := rfl

theorem bitState_toCounter_toWindow (st : BitState) :
    st.toCounter4D.toWindow = taglessLift st.toWindow := rfl

theorem bitState_step_toCounter (st : BitState) (q a s hit : ℕ) :
    (st.step q a s hit).toCounter4D = st.toCounter4D.step q a s := rfl

theorem counter_step_toWindow (w : Window) (q a s hit : ℕ) :
    ((Counter4D.ofWindow w).step q a s).toWindow =
      taglessLift (fullStep w q a s hit) := rfl

private theorem ofWindow_bz (y r ty : ℕ) :
    decide (min y r ≠ 0 ∧ (if min y r = 0 then 0 else ty) ≠ 0) =
      decide (min y r ≠ 0 ∧ decide (y ≠ 0 ∧ ty ≠ 0) = true) := by
  by_cases hrem : min y r = 0
  · simp [hrem]
  · have hy : y ≠ 0 := by omega
    simp [hrem, hy]

/-- Exact 1-bit shift homomorphism: `BitState.ofWindow` commutes with `fullStep`
without losing zero-tag information as cohorts age from `1 → 2 → 3`. -/
theorem ofWindow_fullStep (w : Window) (q a s hit : ℕ) :
    BitState.ofWindow (fullStep w q a s hit) =
      (BitState.ofWindow w).step q a s hit := by
  dsimp only [BitState.ofWindow, BitState.step, fullStep]
  rw [ofWindow_bz]

/-- Why `Age1Bit` overshoots (`6.49×–11.74×`): even when age-1 has `tx = 0` (`x > 0`),
re-projecting via `age1Lift` after one `fullStep` inflates `ty'` from `0` to `2`. -/
theorem age1Lift_inflates_zero_tx (w : Window) (q a s hit : ℕ)
    (hx : w.x ≠ 0) (htx : w.tx = 0) :
    (age1Lift (fullStep (age1Lift w) q a s hit)).ty = 2 ∧
    (bitLift (fullStep (bitLift w) q a s hit)).ty = 0 := by
  simp [age1Lift, bitLift, fullStep, maxTag, bitTag, hx, htx]

theorem validTags_bitLift (w : Window) : ValidTags (bitLift w) := by
  unfold ValidTags bitLift bitTag
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro h) <;> split_ifs <;> omega

theorem validTags_bitState (st : BitState) : ValidTags st.toWindow := by
  unfold ValidTags BitState.toWindow
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro h) <;> split_ifs <;> omega

theorem validTags_taglessLift (w : Window) : ValidTags (taglessLift w) := by
  unfold ValidTags taglessLift maxTag
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro h) <;> split_ifs <;> omega

theorem validTags_fullStep {w : Window} (hw : ValidTags w)
    (q a s t : ℕ) (hsa : s ≤ a) (ht : t < 4) :
    ValidTags (fullStep w q a s (if s = a then 0 else t)) := by
  rcases hw with ⟨hx, _, _, htx, hty, _⟩
  unfold ValidTags fullStep
  dsimp only
  refine ⟨?_, hx, ?_, ?_, htx, ?_⟩
  · intro h
    have : s = a := by omega
    simp [this]
  · intro h
    simp [h]
  · split_ifs <;> omega
  · split_ifs <;> omega

/-! ## 2. Lemma 4.1: Incoming Polynomial Coefficient Monotonicity Across Distinct Radices -/

/-- Coefficientwise dominance on `ℕ[X]`: `grows a b` iff `b = a + p` for some `p ∈ ℕ[X]`. -/
def grows (a b : ℕ[X]) : Prop := ∃ p : ℕ[X], b = a + p

theorem grows_refl (a : ℕ[X]) : grows a a := ⟨0, by simp⟩

theorem grows_trans {a b c : ℕ[X]} (hab : grows a b) (hbc : grows b c) : grows a c := by
  obtain ⟨p, rfl⟩ := hab
  obtain ⟨q, rfl⟩ := hbc
  exact ⟨p + q, by ring⟩

theorem grows_mul {a b c d : ℕ[X]} (hab : grows a b) (hcd : grows c d) :
    grows (a * c) (b * d) := by
  obtain ⟨p, rfl⟩ := hab
  obtain ⟨q, rfl⟩ := hcd
  exact ⟨a * q + p * c + p * q, by ring⟩

theorem grows_pow {a b : ℕ[X]} (hab : grows a b) (n : ℕ) :
    grows (a ^ n) (b ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact grows_refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact grows_mul ih hab

theorem grows_coeff {a b : ℕ[X]} (h : grows a b) (r : ℕ) : a.coeff r ≤ b.coeff r := by
  obtain ⟨p, rfl⟩ := h
  rw [coeff_add]
  exact Nat.le_add_right _ _

private theorem unpack_eq_div_mod (R z j : ℕ) :
    unpack R z j = z / R ^ j % R := by
  induction j generalizing z with
  | zero => simp [unpack]
  | succ j ih => rw [unpack, ih, Nat.div_div_eq_div_mul, pow_succ']

/-- Unpacking `P.eval R` in any radix `R > P.eval 1` recovers `P.coeff r` at every degree `r : ℕ`. -/
theorem polynomial_unpack (P : ℕ[X]) (R : ℕ) (hR : P.eval 1 < R) (r : ℕ) :
    (P.eval R / R ^ r) % R = P.coeff r := by
  have h0R : 0 < R := Nat.zero_le _ |>.trans_lt hR
  let l := P.natDegree + 1
  have hev1 : ∑ i ∈ range l, P.coeff i = P.eval 1 := by
    rw [P.eval_eq_sum_range]
    simp [l]
  have hcoeff_lt : ∀ i < l, P.coeff i < R := by
    intro i hi
    have hle : P.coeff i ≤ ∑ j ∈ range l, P.coeff j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    omega
  by_cases hr : r < l
  · rw [← unpack_eq_div_mod, P.eval_eq_sum_range]
    exact extract R h0R l P.coeff hcoeff_lt r hr
  · have hzero : P.coeff r = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero]
    have h1R : 1 ≤ R := h0R
    have hev_le : P.eval R ≤ (∑ i ∈ range l, P.coeff i) * R ^ P.natDegree := by
      rw [P.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_le : i ≤ P.natDegree := by
        have := mem_range.mp hi
        omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1R hi_le)
    have hpow_pos : 0 < R ^ P.natDegree := Nat.pow_pos h0R
    have hev_lt : P.eval R < R ^ r := by
      calc P.eval R
          ≤ (∑ i ∈ range l, P.coeff i) * R ^ P.natDegree := hev_le
        _ = P.eval 1 * R ^ P.natDegree := by rw [hev1]
        _ < R * R ^ P.natDegree := Nat.mul_lt_mul_of_pos_right hR hpow_pos
        _ = R ^ l := by rw [← pow_succ']
        _ ≤ R ^ r := Nat.pow_le_pow_right h1R (by omega)
    rw [Nat.div_eq_of_lt hev_lt, Nat.zero_mod]

/-- Trinomial slot factor `1 + α X + β X^(q+1)` in `ℕ[X]`. -/
noncomputable def polyLin (α β q : ℕ) : ℕ[X] :=
  1 + Polynomial.C α * Polynomial.X + Polynomial.C β * Polynomial.X ^ (q + 1)

theorem grows_polyLin {α₁ α₂ β₁ β₂ q : ℕ} (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) :
    grows (polyLin α₁ β₁ q) (polyLin α₂ β₂ q) := by
  refine ⟨Polynomial.C (α₂ - α₁) * Polynomial.X +
          Polynomial.C (β₂ - β₁) * Polynomial.X ^ (q + 1), ?_⟩
  have eα : Polynomial.C α₂ = Polynomial.C α₁ + Polynomial.C (α₂ - α₁) := by
    rw [← Polynomial.C_add, Nat.add_sub_of_le hα]
  have eβ : Polynomial.C β₂ = Polynomial.C β₁ + Polynomial.C (β₂ - β₁) := by
    rw [← Polynomial.C_add, Nat.add_sub_of_le hβ]
  unfold polyLin
  rw [eα, eβ]
  ring

theorem joinedRate_mono (a slot c₁ c₂ : ℕ) (ha : a = 2 ∨ a = 3)
    (_hc1 : 1 ≤ c₁) (hc : c₁ ≤ c₂) (hc2 : c₂ ≤ 4) :
    JoinedAge.Gate.rate a slot c₁ ≤ JoinedAge.Gate.rate a slot c₂ := by
  rcases ha with rfl | rfl <;> unfold JoinedAge.Gate.rate <;> split_ifs <;> omega

noncomputable def polyBand (tag count : ℕ) (f : ℕ → ℕ[X]) : ℕ[X] :=
  let t := if tag = 3 then 2 else tag
  let used := min t count
  let high := if t = 2 then 1 else 0
  f 1 ^ (count - used) * (f 2 ^ (used - high) * f 4 ^ high)

private theorem polyLin_eval (α β q R : ℕ) :
    (polyLin α β q).eval R = 1 + α * R + β * R ^ (q + 1) := by
  simp only [polyLin, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]

attribute [local irreducible] polyLin

/-- Per-slot polynomial factor at scaled rate `s = D / 4096`. -/
noncomputable def polySlot (s q a c : ℕ) : ℕ[X] :=
  polyLin (JoinedAge.Gate.rate a 0 c * s) (JoinedAge.Gate.rate a 2 c * s) q

private theorem polySlot_eval (s q a c R : ℕ) :
    (polySlot s q a c).eval R =
      1 + JoinedAge.Gate.rate a 0 c * s * R +
          JoinedAge.Gate.rate a 2 c * s * R ^ (q + 1) :=
  polyLin_eval _ _ q R

private theorem grows_polySlot (s q a c₁ c₂ : ℕ) (ha : a = 2 ∨ a = 3)
    (hc1 : 1 ≤ c₁) (hc : c₁ ≤ c₂) (hc2 : c₂ ≤ 4) :
    grows (polySlot s q a c₁) (polySlot s q a c₂) :=
  grows_polyLin (Nat.mul_le_mul_right s (joinedRate_mono a 0 c₁ c₂ ha hc1 hc hc2))
                (Nat.mul_le_mul_right s (joinedRate_mono a 2 c₁ c₂ ha hc1 hc hc2))

attribute [local irreducible] polySlot

/-- Polynomial lift of `JoinedAge.Gate.mass` into `ℕ[X]` (`E = X`, `L = X^(q+1)`). -/
noncomputable def polyMass (D num q k x y z b t : ℕ) : ℕ[X] :=
  let adjusted := fun a c => if (a = 2 ∧ b = 3 ∨ a = 3 ∧ t = 3) ∧ c = 2 then 1 else c
  let part := fun a c => polySlot (D / 4096) q a (adjusted a c)
  polyBand b y (part 2) * polyBand t z (part 3) * (polyLin num num q) ^ (q - k - x - y - z)

private theorem polyBand_eval (tag count : ℕ) (f : ℕ → ℕ[X]) (R : ℕ) :
    (polyBand tag count f).eval R =
      JoinedAge.Gate.band tag count (fun c => (f c).eval R) := by
  simp only [polyBand, JoinedAge.Gate.band, eval_mul, eval_pow]

theorem polyMass_eval (D num q k x y z b t R : ℕ) :
    (polyMass D num q k x y z b t).eval R =
      JoinedAge.Gate.mass D num q k x y z b t R (R ^ (q + 1)) := by
  simp only [polyMass, JoinedAge.Gate.mass, eval_mul, eval_pow,
    polyBand_eval, polySlot_eval, polyLin_eval]

theorem joinedWord_eq_coeff (D num q k x y z b t r : ℕ) :
    JoinedAge.Gate.word D num q k x y z b t r =
      (polyMass D num q k x y z b t).coeff r := by
  unfold JoinedAge.Gate.word
  let R := JoinedAge.Gate.base D num q k x y z b t
  change (JoinedAge.Gate.mass D num q k x y z b t R (R ^ (q + 1)) / R ^ r) % R = _
  rw [← polyMass_eval]
  apply polynomial_unpack
  have h1 := polyMass_eval D num q k x y z b t 1
  simp only [one_pow] at h1
  unfold R JoinedAge.Gate.base
  omega

private theorem polyBand_zero_succ2 (k : ℕ) (f : ℕ → ℕ[X]) :
    polyBand 0 (k + 2) f = f 1 ^ (k + 2) := by
  unfold polyBand
  have hit : (if 0 = 3 then 2 else 0) = 0 := rfl
  have h2 : (if 0 = 2 then 1 else 0) = 0 := rfl
  dsimp only
  rw [hit, show min 0 (k + 2) = 0 by omega, h2]
  simp only [Nat.sub_zero, pow_zero, mul_one]

private theorem polyBand_one_succ2 (k : ℕ) (f : ℕ → ℕ[X]) :
    polyBand 1 (k + 2) f = f 1 ^ k * (f 2 * f 1) := by
  unfold polyBand
  have hit : (if 1 = 3 then 2 else 1) = 1 := rfl
  have h2 : (if 1 = 2 then 1 else 0) = 0 := rfl
  dsimp only
  rw [hit, show min 1 (k + 2) = 1 by omega, h2,
      show k + 2 - 1 = k + 1 by omega, pow_succ, Nat.sub_zero, pow_one, pow_zero, mul_one]
  ring

private theorem polyBand_two_succ2 (k : ℕ) (f : ℕ → ℕ[X]) :
    polyBand 2 (k + 2) f = f 1 ^ k * (f 2 * f 4) := by
  unfold polyBand
  have hit : (if 2 = 3 then 2 else 2) = 2 := rfl
  have h2 : (if 2 = 2 then 1 else 0) = 1 := rfl
  dsimp only
  rw [hit, show min 2 (k + 2) = 2 by omega, h2,
      show k + 2 - 2 = k by omega, show (2 : ℕ) - 1 = 1 by rfl, pow_one, pow_one]

private theorem polyBand_three_succ2 (k : ℕ) (f : ℕ → ℕ[X]) :
    polyBand 3 (k + 2) f = f 1 ^ k * (f 2 * f 4) := by
  unfold polyBand
  have hit : (if 3 = 3 then 2 else 3) = 2 := rfl
  have h2 : (if 2 = 2 then 1 else 0) = 1 := rfl
  dsimp only
  rw [hit, show min 2 (k + 2) = 2 by omega, h2,
      show k + 2 - 2 = k by omega, show (2 : ℕ) - 1 = 1 by rfl, pow_one, pow_one]

private theorem grows_polyBand_le_bitTag (g : ℕ → ℕ[X])
    (g12 : grows (g 1) (g 2)) (g14 : grows (g 1) (g 4)) (g24 : grows (g 2) (g 4))
    (m t : ℕ) (ht : t < 4) (h0 : m = 0 → t = 0) :
    grows (polyBand t m (fun c => g (if t = 3 ∧ c = 2 then 1 else c)))
          (polyBand (bitTag m t) m (fun c => g (if bitTag m t = 3 ∧ c = 2 then 1 else c))) := by
  rcases m with _ | _ | k
  · have ht0 : t = 0 := h0 rfl
    subst ht0
    exact grows_refl _
  · interval_cases t
    · exact grows_refl _
    · have hb : bitTag 1 1 = 2 := rfl
      rw [hb]
      simpa [polyBand] using g24
    · exact grows_refl _
    · have hb : bitTag 1 3 = 2 := rfl
      rw [hb]
      simpa [polyBand] using grows_refl (g 4)
  · interval_cases t
    · have hb : bitTag (k + 2) 0 = 0 := by simp [bitTag]
      rw [hb]
      exact grows_refl _
    · have hb : bitTag (k + 2) 1 = 2 := by simp [bitTag]
      rw [hb, polyBand_one_succ2, polyBand_two_succ2]
      exact grows_mul (grows_refl _) (grows_mul (grows_refl _) g14)
    · have hb : bitTag (k + 2) 2 = 2 := by simp [bitTag]
      rw [hb]
      exact grows_refl _
    · have hb : bitTag (k + 2) 3 = 2 := by simp [bitTag]
      rw [hb, polyBand_three_succ2, polyBand_two_succ2]
      exact grows_mul (grows_refl _) (grows_mul g12 (grows_refl _))

private theorem grows_polyBand_bitTag_le_maxTag (g : ℕ → ℕ[X])
    (g12 : grows (g 1) (g 2)) (g14 : grows (g 1) (g 4))
    (m t : ℕ) :
    grows (polyBand (bitTag m t) m (fun c => g (if bitTag m t = 3 ∧ c = 2 then 1 else c)))
          (polyBand (maxTag m) m (fun c => g (if maxTag m = 3 ∧ c = 2 then 1 else c))) := by
  rcases m with _ | _ | k
  · have hb : bitTag 0 t = 0 := by simp [bitTag]
    have hm : maxTag 0 = 0 := rfl
    rw [hb, hm]
    exact grows_refl _
  · by_cases ht : t = 0
    · subst ht
      have hb : bitTag 1 0 = 0 := rfl
      have hm : maxTag 1 = 2 := rfl
      rw [hb, hm]
      simpa [polyBand] using g14
    · have hb : bitTag 1 t = 2 := by simp [bitTag, ht]
      have hm : maxTag 1 = 2 := rfl
      rw [hb, hm]
      exact grows_refl _
  · by_cases ht : t = 0
    · subst ht
      have hb : bitTag (k + 2) 0 = 0 := by simp [bitTag]
      have hm : maxTag (k + 2) = 2 := by simp [maxTag]
      rw [hb, hm, polyBand_zero_succ2, polyBand_two_succ2]
      change grows (g 1 ^ (k + 2)) (g 1 ^ k * (g 2 * g 4))
      have hpow : g 1 ^ (k + 2) = g 1 ^ k * (g 1 * g 1) := by
        rw [pow_succ, pow_succ]
        ring
      rw [hpow]
      exact grows_mul (grows_refl _) (grows_mul g12 g14)
    · have hb : bitTag (k + 2) t = 2 := by simp [bitTag, ht]
      have hm : maxTag (k + 2) = 2 := by simp [maxTag]
      rw [hb, hm]
      exact grows_refl _

private theorem polyMass_eq_clean (D num q k x y z b t : ℕ) :
    polyMass D num q k x y z b t =
      polyBand b y (fun c => polySlot (D / 4096) q 2 (if b = 3 ∧ c = 2 then 1 else c)) *
      polyBand t z (fun c => polySlot (D / 4096) q 3 (if t = 3 ∧ c = 2 then 1 else c)) *
      (polyLin num num q) ^ (q - k - x - y - z) := by
  have h2 : (fun c => if (2 = 2 ∧ b = 3 ∨ 2 = 3 ∧ t = 3) ∧ c = 2 then 1 else c) =
      (fun c => if b = 3 ∧ c = 2 then 1 else c) := by
    funext c; simp
  have h3 : (fun c => if (3 = 2 ∧ b = 3 ∨ 3 = 3 ∧ t = 3) ∧ c = 2 then 1 else c) =
      (fun c => if t = 3 ∧ c = 2 then 1 else c) := by
    funext c; simp
  unfold polyMass
  dsimp only
  have f2 : (fun c => polySlot (D / 4096) q 2
      (if (2 = 2 ∧ b = 3 ∨ 2 = 3 ∧ t = 3) ∧ c = 2 then 1 else c)) =
      (fun c => polySlot (D / 4096) q 2 (if b = 3 ∧ c = 2 then 1 else c)) := by
    funext c
    exact congrArg (polySlot (D / 4096) q 2) (congrFun h2 c)
  have f3 : (fun c => polySlot (D / 4096) q 3
      (if (3 = 2 ∧ b = 3 ∨ 3 = 3 ∧ t = 3) ∧ c = 2 then 1 else c)) =
      (fun c => polySlot (D / 4096) q 3 (if t = 3 ∧ c = 2 then 1 else c)) := by
    funext c
    exact congrArg (polySlot (D / 4096) q 3) (congrFun h3 c)
  rw [f2, f3]

/-- **Lemma 4.1a (`w ≤ bitLift w` on `JoinedAge.Gate.word`)**: `BitTag4D` dominates every
unpacked incoming polynomial coefficient of `w` across their distinct `JoinedAge.Gate.base` radices. -/
theorem joinedWord_le_bitLift {w : Window} (hw : ValidTags w)
    (D num q r : ℕ) :
    JoinedAge.Gate.word D num q w.k w.x w.y w.z w.ty w.tz r ≤
      JoinedAge.Gate.word D num q w.k w.x w.y w.z
        (bitTag w.y w.ty) (bitTag w.z w.tz) r := by
  rcases hw with ⟨_, hy0, hz0, _, hty, htz⟩
  rw [joinedWord_eq_coeff, joinedWord_eq_coeff]
  apply grows_coeff
  rw [polyMass_eq_clean, polyMass_eq_clean]
  set s := D / 4096
  refine grows_mul (grows_mul ?_ ?_) (grows_refl _)
  · exact grows_polyBand_le_bitTag (polySlot s q 2)
      (grows_polySlot s q 2 1 2 (Or.inl rfl) (by decide) (by decide) (by decide))
      (grows_polySlot s q 2 1 4 (Or.inl rfl) (by decide) (by decide) (by decide))
      (grows_polySlot s q 2 2 4 (Or.inl rfl) (by decide) (by decide) (by decide))
      w.y w.ty hty hy0
  · exact grows_polyBand_le_bitTag (polySlot s q 3)
      (grows_polySlot s q 3 1 2 (Or.inr rfl) (by decide) (by decide) (by decide))
      (grows_polySlot s q 3 1 4 (Or.inr rfl) (by decide) (by decide) (by decide))
      (grows_polySlot s q 3 2 4 (Or.inr rfl) (by decide) (by decide) (by decide))
      w.z w.tz htz hz0

/-- **Lemma 4.1b (`bitLift w ≤ taglessLift w` on `JoinedAge.Gate.word`)**: `BitTag4D` is
dominated coefficient-by-coefficient by `Tagless4D`. -/
theorem joinedWord_bitLift_le_tagless (w : Window) (D num q r : ℕ) :
    JoinedAge.Gate.word D num q w.k w.x w.y w.z
        (bitTag w.y w.ty) (bitTag w.z w.tz) r ≤
      JoinedAge.Gate.word D num q w.k w.x w.y w.z
        (maxTag w.y) (maxTag w.z) r := by
  rw [joinedWord_eq_coeff, joinedWord_eq_coeff]
  apply grows_coeff
  rw [polyMass_eq_clean, polyMass_eq_clean]
  set s := D / 4096
  refine grows_mul (grows_mul ?_ ?_) (grows_refl _)
  · exact grows_polyBand_bitTag_le_maxTag (polySlot s q 2)
      (grows_polySlot s q 2 1 2 (Or.inl rfl) (by decide) (by decide) (by decide))
      (grows_polySlot s q 2 1 4 (Or.inl rfl) (by decide) (by decide) (by decide))
      w.y w.ty
  · exact grows_polyBand_bitTag_le_maxTag (polySlot s q 3)
      (grows_polySlot s q 3 1 2 (Or.inr rfl) (by decide) (by decide) (by decide))
      (grows_polySlot s q 3 1 4 (Or.inr rfl) (by decide) (by decide) (by decide))
      w.z w.tz

/-! ## 3. Lemma 4.2: Terminal Badge-Budget and 6-Bit Flag-Menu Monotonicity -/

theorem budget_eraseThree_le_bitTag (a t : ℕ) (h0 : a = 0 → t = 0) :
    budget (eraseThree t) ≤ budget (eraseThree (bitTag a t)) ∧
    bitTag a t ≠ 3 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have ht0 : t = 0 := h0 rfl
    subst ht0
    simp [budget, eraseThree, bitTag]
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [budget, eraseThree, bitTag]
    · have hb : bitTag a t = 2 := by
        unfold bitTag
        have : ¬(a = 0 ∨ t = 0) := by omega
        simp [this]
      rw [hb]
      refine ⟨?_, by decide⟩
      have hr : budget (eraseThree 2) = 4 := rfl
      rw [hr]
      unfold budget
      split_ifs <;> omega

theorem budget_eraseThree_bitTag_le_maxTag (a t : ℕ) :
    budget (eraseThree (bitTag a t)) ≤ budget (eraseThree (maxTag a)) ∧
    maxTag a ≠ 3 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [budget, eraseThree, bitTag, maxTag]
  · have hm : maxTag a = 2 := by
      unfold maxTag
      have : a ≠ 0 := by omega
      simp [this]
    rw [hm]
    refine ⟨?_, by decide⟩
    have hr : budget (eraseThree 2) = 4 := rfl
    rw [hr]
    unfold budget
    split_ifs <;> omega

/-- Per-bucket 2-bit flag admissibility (`(a_low, a_high) ∈ Bool²`) at terminal block `b = 7`:
`t = 0` permits `{(0,0)}`, `t = 1` permits `{(0,0),(1,0)}`, `t = 3` permits `{(0,0),(0,1)}`,
and `t = 2` permits all `a_low + a_high ≤ m`. -/
def legalBucketFlag (m t : ℕ) (low high : Bool) : Prop :=
  low.toNat + high.toNat ≤ m ∧
  (low = true → t = 1 ∨ t = 2) ∧
  (high = true → t = 2 ∨ t = 3)

/-- Full 6-bit terminal flag admissibility across age buckets `(x, y, z)`. -/
def legalWindowFlags (w : Window) (f : Fin 6 → Bool) : Prop :=
  legalBucketFlag w.x w.tx (f 0) (f 1) ∧
  legalBucketFlag w.y w.ty (f 2) (f 3) ∧
  legalBucketFlag w.z w.tz (f 4) (f 5)

theorem legalBucketFlag_le_bitTag {m t : ℕ} (_ht : t < 4) (h0 : m = 0 → t = 0)
    {low high : Bool} (h : legalBucketFlag m t low high) :
    legalBucketFlag m (bitTag m t) low high := by
  rcases h with ⟨hsum, hlow, hhigh⟩
  refine ⟨hsum, ?_, ?_⟩
  · intro hl
    have ht0 : t ≠ 0 := by have := hlow hl; omega
    have hm : m ≠ 0 := by intro hm0; exact ht0 (h0 hm0)
    simp [bitTag, hm, ht0]
  · intro hh
    have ht0 : t ≠ 0 := by have := hhigh hh; omega
    have hm : m ≠ 0 := by intro hm0; exact ht0 (h0 hm0)
    simp [bitTag, hm, ht0]

theorem legalBucketFlag_bitTag_le_maxTag (m t : ℕ)
    {low high : Bool} (h : legalBucketFlag m (bitTag m t) low high) :
    legalBucketFlag m (maxTag m) low high := by
  rcases h with ⟨hsum, hlow, hhigh⟩
  by_cases hm : m = 0
  · subst hm
    simpa [bitTag, maxTag] using ⟨hsum, hlow, hhigh⟩
  · simp [maxTag, hm, legalBucketFlag, hsum]

theorem legalWindowFlags_mono_bitLift {w : Window} (hw : ValidTags w)
    {f : Fin 6 → Bool} (hf : legalWindowFlags w f) :
    legalWindowFlags (bitLift w) f := by
  rcases hw with ⟨hx0, hy0, hz0, htx, hty, htz⟩
  exact ⟨legalBucketFlag_le_bitTag htx hx0 hf.1,
         legalBucketFlag_le_bitTag hty hy0 hf.2.1,
         legalBucketFlag_le_bitTag htz hz0 hf.2.2⟩

theorem legalWindowFlags_mono_tagless (w : Window)
    {f : Fin 6 → Bool} (hf : legalWindowFlags (bitLift w) f) :
    legalWindowFlags (taglessLift w) f :=
  ⟨legalBucketFlag_bitTag_le_maxTag w.x w.tx hf.1,
   legalBucketFlag_bitTag_le_maxTag w.y w.ty hf.2.1,
   legalBucketFlag_bitTag_le_maxTag w.z w.tz hf.2.2⟩

/-- **Lemma 4.2 (`Finset.sup` over terminal flag choices)**: for any tag-independent
side filter `P` (such as cold-lane bounds or `near`/`away` projections) and any profile
score `G` depending only on `(k, x, y, z)` and `f`, the supremum over admissible terminal
flags satisfies `sup(w) ≤ sup(bitLift w) ≤ sup(taglessLift w)`. -/
theorem terminalFlagSup_sandwich {w : Window} (hw : ValidTags w)
    (P : (Fin 6 → Bool) → Prop) [DecidablePred P]
    [DecidablePred (legalWindowFlags w)]
    [DecidablePred (legalWindowFlags (bitLift w))]
    [DecidablePred (legalWindowFlags (taglessLift w))]
    (G : (Fin 6 → Bool) → ℕ) :
    (univ.filter (fun f => legalWindowFlags w f ∧ P f)).sup G ≤
      (univ.filter (fun f => legalWindowFlags (bitLift w) f ∧ P f)).sup G ∧
    (univ.filter (fun f => legalWindowFlags (bitLift w) f ∧ P f)).sup G ≤
      (univ.filter (fun f => legalWindowFlags (taglessLift w) f ∧ P f)).sup G := by
  constructor
  · apply Finset.sup_mono
    intro f hf
    rcases mem_filter.mp hf with ⟨hmem, hleg, hp⟩
    exact mem_filter.mpr ⟨hmem, legalWindowFlags_mono_bitLift hw hleg, hp⟩
  · apply Finset.sup_mono
    intro f hf
    rcases mem_filter.mp hf with ⟨hmem, hleg, hp⟩
    exact mem_filter.mpr ⟨hmem, legalWindowFlags_mono_tagless w hleg, hp⟩

/-! ## 4. Theorem 4.3: `LightCost.costN` and Multi-Step Backward Walk Sandwich -/

theorem sumTo_mono {f g : ℕ → ℕ} (n : ℕ) (h : ∀ i < n, f i ≤ g i) :
    sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ]
    exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem billN_mono (q n : ℕ) {M₁ M₂ : ℕ → ℕ}
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hM : ∀ r, M₁ r ≤ M₂ r) (s hb t : ℕ) :
    billN q n M₁ W s hb t ≤ billN q n M₂ W s hb t := by
  unfold billN
  exact sumTo_mono (n + 1) fun e _ => Nat.mul_le_mul_right _ (hM _)

theorem costN_mono (D R q k x n : ℕ) {M₁ M₂ : ℕ → ℕ}
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {F₁ F₂ : ℕ → ℕ → ℕ → ℕ}
    (hM : ∀ r, M₁ r ≤ M₂ r)
    (hF : ∀ hb < 2, ∀ s ≤ k + n, ∀ t < 4,
      F₁ hb s (if s = k + n then 0 else t) ≤ F₂ hb s (if s = k + n then 0 else t)) :
    costN D R q k x n M₁ W F₁ ≤ costN D R q k x n M₂ W F₂ := by
  unfold costN
  split_ifs with hkx
  · refine Nat.mul_le_mul_left _ ?_
    refine sumTo_mono (k + n + 1) fun s hs => ?_
    refine sumTo_mono 2 fun hb hhb => ?_
    refine sumTo_mono 4 fun t ht => ?_
    exact Nat.mul_le_mul (billN_mono q n W hM s hb t)
      (hF hb hhb s (Nat.lt_succ_iff.mp hs) t ht)
  · exact le_rfl

/-- Unpacked incoming polynomial word via `JoinedAge.Gate.word` (Init-computable and
proven equal to `RefinedGate.capCode` unpacking in `JoinedAgeGateEq.word_eq`). -/
def incomingWordN (D num : ℕ → ℕ) (q b : ℕ) (w : Window) (r : ℕ) : ℕ :=
  JoinedAge.Gate.word (D b) (num b) q w.k w.x w.y w.z w.ty w.tz r

/-- Full 7D `Window` backward walk over `m` steps starting at block `b`. -/
def trueWalk (D num R : ℕ → ℕ) (q : ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (term : ℕ → Window → ℕ) : ℕ → ℕ → ℕ → Window → ℕ
  | 0, _, hb, w => term hb w
  | m + 1, b, _, w =>
      sumTo (fun n =>
        costN (D b) (R b) q w.k w.x n
          (incomingWordN D num q b w) (W b w.k)
          (fun hb' s hit => trueWalk D num R q W term m (b + 1) hb' (fullStep w q (w.k + n) s hit)))
        (q + 1)

/-- `BitTag4D` backward walk over `m` steps, operating strictly on the `1`-bit-per-age
`BitState` (`8` tag states instead of `64`). -/
def bitWalk (D num R : ℕ → ℕ) (q : ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (term : ℕ → Window → ℕ) : ℕ → ℕ → ℕ → BitState → ℕ
  | 0, _, hb, st => term hb st.toWindow
  | m + 1, b, _, st =>
      sumTo (fun n =>
        costN (D b) (R b) q st.k st.x n
          (incomingWordN D num q b st.toWindow) (W b st.k)
          (fun hb' s hit => bitWalk D num R q W term m (b + 1) hb' (st.step q (st.k + n) s hit)))
        (q + 1)

/-- `Tagless4D` backward walk over `m` steps, operating strictly on 4D counters `(k, x, y, z)`. -/
def taglessWalk (D num R : ℕ → ℕ) (q : ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (term : ℕ → Window → ℕ) : ℕ → ℕ → ℕ → Counter4D → ℕ
  | 0, _, hb, c => term hb c.toWindow
  | m + 1, b, _, c =>
      sumTo (fun n =>
        costN (D b) (R b) q c.k c.x n
          (incomingWordN D num q b c.toWindow) (W b c.k)
          (fun hb' s _hit => taglessWalk D num R q W term m (b + 1) hb' (c.step q (c.k + n) s)))
        (q + 1)

/-- **Theorem 4.3a (`trueWalk ≤ bitWalk`)**: `BitTag4D` is a sound upper bound on the full
7D `Window` backward walk at every horizon `m`. -/
theorem trueWalk_le_bitWalk (D num R : ℕ → ℕ) (q : ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (term : ℕ → Window → ℕ)
    (hterm : ∀ hb < 2, ∀ w : Window, ValidTags w → term hb w ≤ term hb (bitLift w))
    (m b hb : ℕ) (hhb : hb < 2) {w : Window} (hw : ValidTags w) :
    trueWalk D num R q W term m b hb w ≤
      bitWalk D num R q W term m b hb (BitState.ofWindow w) := by
  induction m generalizing b hb w with
  | zero =>
    simp only [trueWalk, bitWalk, ofWindow_toWindow]
    exact hterm hb hhb w hw
  | succ m ih =>
    simp only [trueWalk, bitWalk]
    refine sumTo_mono (q + 1) fun n _ => ?_
    change costN (D b) (R b) q w.k w.x n (incomingWordN D num q b w) (W b w.k) _ ≤
      costN (D b) (R b) q w.k w.x n (incomingWordN D num q b (BitState.ofWindow w).toWindow)
        (W b w.k) _
    refine costN_mono (D b) (R b) q w.k w.x n (W b w.k) ?_ ?_
    · intro r
      rw [ofWindow_toWindow]
      exact joinedWord_le_bitLift hw (D b) (num b) q r
    · intro hb' hhb' s hsa t ht
      let hit := if s = w.k + n then 0 else t
      have hw' : ValidTags (fullStep w q (w.k + n) s hit) :=
        validTags_fullStep hw q (w.k + n) s t hsa ht
      have hstep : (BitState.ofWindow w).step q ((BitState.ofWindow w).k + n) s hit =
          BitState.ofWindow (fullStep w q (w.k + n) s hit) :=
        (ofWindow_fullStep w q (w.k + n) s hit).symm
      rw [hstep]
      exact ih (b + 1) hb' hhb' hw'

/-- **Theorem 4.3b (`bitWalk ≤ taglessWalk`)**: `BitTag4D` is pointwise tighter than or
equal to `Tagless4D` on every `BitState` at every horizon `m`. -/
theorem bitWalk_le_taglessWalk (D num R : ℕ → ℕ) (q : ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (term : ℕ → Window → ℕ)
    (hterm : ∀ hb < 2, ∀ w : Window, ValidTags w → term hb w ≤ term hb (taglessLift w))
    (m b hb : ℕ) (hhb : hb < 2) (st : BitState) :
    bitWalk D num R q W term m b hb st ≤
      taglessWalk D num R q W term m b hb st.toCounter4D := by
  induction m generalizing b hb st with
  | zero =>
    simp only [bitWalk, taglessWalk, bitState_toCounter_toWindow]
    exact hterm hb hhb st.toWindow (validTags_bitState st)
  | succ m ih =>
    simp only [bitWalk, taglessWalk]
    refine sumTo_mono (q + 1) fun n _ => ?_
    change costN (D b) (R b) q st.k st.x n (incomingWordN D num q b st.toWindow) (W b st.k) _ ≤
      costN (D b) (R b) q st.k st.x n (incomingWordN D num q b st.toCounter4D.toWindow)
        (W b st.k) _
    refine costN_mono (D b) (R b) q st.k st.x n (W b st.k) ?_ ?_
    · intro r
      rw [bitState_toCounter_toWindow]
      have h1 := joinedWord_le_bitLift (validTags_bitState st) (D b) (num b) q r
      have h2 := joinedWord_bitLift_le_tagless st.toWindow (D b) (num b) q r
      exact le_trans h1 h2
    · intro hb' hhb' s _hsa t _ht
      let hit := if s = st.k + n then 0 else t
      have hstep : st.toCounter4D.step q (st.toCounter4D.k + n) s =
          (st.step q (st.k + n) s hit).toCounter4D := rfl
      rw [hstep]
      exact ih (b + 1) hb' hhb' (st.step q (st.k + n) s hit)

/-- **Combined Sandwich Theorem (`trueWalk ≤ bitWalk ≤ taglessWalk`)**: for every reachable
window `w`, `BitTag4D` sandwiches between the exact 7D walk and `Tagless4D`. -/
theorem retain_walk_sandwich (D num R : ℕ → ℕ) (q : ℕ)
    (W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (term : ℕ → Window → ℕ)
    (hterm_bit : ∀ hb < 2, ∀ w : Window, ValidTags w → term hb w ≤ term hb (bitLift w))
    (hterm_tag : ∀ hb < 2, ∀ w : Window, ValidTags w → term hb w ≤ term hb (taglessLift w))
    (m b hb : ℕ) (hhb : hb < 2) {w : Window} (hw : ValidTags w) :
    trueWalk D num R q W term m b hb w ≤
      bitWalk D num R q W term m b hb (BitState.ofWindow w) ∧
    bitWalk D num R q W term m b hb (BitState.ofWindow w) ≤
      taglessWalk D num R q W term m b hb (Counter4D.ofWindow w) :=
  ⟨trueWalk_le_bitWalk D num R q W term hterm_bit m b hb hhb hw,
   bitWalk_le_taglessWalk D num R q W term hterm_tag m b hb hhb (BitState.ofWindow w)⟩

#print axioms ofWindow_fullStep
#print axioms age1Lift_inflates_zero_tx
#print axioms polynomial_unpack
#print axioms joinedWord_le_bitLift
#print axioms joinedWord_bitLift_le_tagless
#print axioms terminalFlagSup_sandwich
#print axioms retain_walk_sandwich

end Uniform2752.RetainMajorant
