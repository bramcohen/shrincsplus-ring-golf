import OfferScreens2752

/-! Section 3.3. How many extra one-block charges on every wide scan
would preserve its advantage over the strict scan? Compare the actual
finite expectations at the contest rate. -/

namespace Uniform2752.Offers
open Alias29.Contest ShrincsGolf Finset
open scoped BigOperators
open Uniform2753.CountScreen.Rates (powUpper pow_le_upper)
open Uniform2752.Bridge (wide strict)
set_option autoImplicit false

/-- Maximum extra blocks per scan in count-screen order, starting at 722181 offers. -/
def allowance : Nat → Nat | 0 => 21 | 1 => 138 | 2 => 21 | _ => 142

namespace Bounds

def low : ℚ := 1 + 2961384019 / 10^15
def high : ℚ := 1 + 2961384022 / 10^15

/-- Sandwich the real rate between two rationals by keeping the
quadratic term of the exponential on both sides. -/
theorem rates : (low : ℝ) ≤ blockRate BUDGET_SIGN ∧ blockRate BUDGET_SIGN ≤ (high : ℝ) := by
  rw [blockRate, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have h : 0 ≤ (16 : ℝ) / BUDGET_SIGN := by positivity
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h))
    unfold BUDGET_SIGN
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 3)
    norm_num [sum_range_succ, Nat.factorial, low]
  · refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h)).trans ?_
    unfold BUDGET_SIGN
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 3) (by decide)).trans ?_
    norm_num [sum_range_succ, Nat.factorial, high]

/-- Use the same upward rounding on the reciprocal for a lower bound. -/
def powLower (q : ℚ) (k n : Nat) := (powUpper q⁻¹ k n)⁻¹

theorem lower_le_pow (q : ℚ) (hq : 0 < q) (k n : Nat) (hn : n < 2^k) :
    powLower q k n ≤ q^n := by
  have h := pow_le_upper _ (inv_nonneg.mpr hq.le) k n hn
  rw [inv_pow] at h
  simpa only [one_div, inv_inv, powLower] using
    (one_div_le_one_div_of_le (inv_pos.mpr (pow_pos hq _)) h)

def lower (d : Bridge.Data) (i : Nat) :=
  let p := Bridge.chance d i
  let q := low * (1 - p)
  (low * p - powUpper q 21 (d.O i) * (low - 1)) / (1 - q)

def upper (d : Bridge.Data) (i : Nat) :=
  let p := Bridge.chance d i
  let q := high * (1 - p)
  (high * p - powLower q 21 (d.O i) * (high - 1)) / (1 - q)

def Valid (d : Bridge.Data) (i : Nat) : Prop :=
  let p := Bridge.chance d i
  d.O i < 2^21 ∧ 0 < low * (1-p) ∧ low * (1-p) < 1 ∧
    0 < high * (1-p) ∧ high * (1-p) < 1

def discount : ℚ := 1 / 100

/-- The factor of the one-step difference and the base case at zero slots. -/
def Guard (d : Bridge.Data) (i : Nat) : Prop :=
  let factor := (1 - matchChance i) * discount + (matchChance i - Bridge.chance d i)
  0 ≤ factor ∧ Alt131.ZR * factor ≤ discount ∧ (d.SR i / 10^10 : ℚ) ≤ 2

def lower14 (d : Bridge.Data) (i : Nat) := lower d i - discount ^ 14

def Checks (i : Nat) : Prop :=
  Valid wide i ∧ Valid strict i ∧ Guard wide i ∧ Guard strict i ∧
  allowance i + 1 < 2^8 ∧ 0 ≤ lower14 wide i ∧
  powUpper high 8 (allowance i) * upper wide i < lower14 strict i ∧
  upper strict i < powLower low 8 (allowance i + 1) * lower14 wide i

instance (i : Nat) : Decidable (Checks i) := by unfold Checks Valid Guard; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem checked : ∀ i < 4, Checks i := by decide +kernel

variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X] {hit : Finset X}
    {d : Bridge.Data} {i : Nat}

theorem exact_price (eq : mass hit = (Bridge.chance d i : ℝ))
    {r : ℚ} (den : r * (1 - Bridge.chance d i) < 1) :
    let p := Bridge.chance d i
    let q := r * (1 - p)
    price r hit (d.O i) = (((r*p - q^(d.O i) * (r - 1)) / (1-q) : ℚ) : ℝ) := by
  dsimp only
  have pos := (Rat.cast_lt (K := ℝ)).mpr den
  push_cast at pos ⊢
  rw [eq_div_iff (sub_pos.mpr pos).ne', mul_comm]
  simpa only [eq] using price_identity (r : ℝ) hit (d.O i)

theorem price_bounds (eq : mass hit = (Bridge.chance d i : ℝ)) (ok : Valid d i) :
    (lower d i : ℝ) ≤ price (blockRate BUDGET_SIGN) hit (d.O i) ∧
    price (blockRate BUDGET_SIGN) hit (d.O i) ≤ (upper d i : ℝ) := by
  obtain ⟨cap, lp, ld, hp, hd⟩ := ok
  constructor
  · refine le_trans ?_ (show price (low : ℝ) hit (d.O i) ≤ _ from
      expect_le_expect fun _ _ => pow_le_pow_left₀ (by norm_num [low]) rates.1 _)
    rw [exact_price eq ld]
    exact Rat.cast_le.mpr (div_le_div_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right
        (pow_le_upper _ lp.le _ _ cap) (by norm_num [low])) _) (sub_nonneg.mpr ld.le))
  · refine le_trans (show _ ≤ price (high : ℝ) hit (d.O i) from
      expect_le_expect fun _ _ =>
        pow_le_pow_left₀ (zero_le_one.trans (blockRate_one _)) rates.2 _) ?_
    rw [exact_price eq hd]
    exact Rat.cast_le.mpr (div_le_div_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_right
        (lower_le_pow _ hp _ _ cap) (by norm_num [high])) _) (sub_nonneg.mpr hd.le))

theorem slot_bounds {m : Finset X} (eq : mass hit = (Bridge.chance d i : ℝ))
    (em : mass m = (matchChance i : ℝ)) (sub : hit ⊆ m)
    (gate : Bridge.Gates d i) (ok : Valid d i) (guard : Guard d i) :
    (lower14 d i : ℝ) ≤ slotPrice (blockRate BUDGET_SIGN) m hit (d.O i) 14 ∧
    slotPrice (blockRate BUDGET_SIGN) m hit (d.O i) 14 ≤ (upper d i : ℝ) := by
  obtain ⟨nonneg, step, two⟩ := guard
  have f := (Rat.cast_le (K := ℝ)).mpr nonneg
  have g := (Rat.cast_le (K := ℝ)).mpr step
  have t := (Rat.cast_le (K := ℝ)).mpr two
  push_cast at f g t
  rw [← em, ← eq] at f g
  have gap := slot_gap sub (blockRate_one BUDGET_SIGN)
    (by norm_num [discount] : (0 : ℝ) ≤ discount)
    ((mul_le_mul_of_nonneg_right rate_le f).trans g)
    (fun n => (price_le_sr hit n d eq gate).trans t) (d.O i) 14
  obtain ⟨lo, hi⟩ := price_bounds eq ok
  refine ⟨?_, (slotPrice_le sub (blockRate_one _) _ _).trans hi⟩
  rw [lower14, Rat.cast_sub, Rat.cast_pow]
  exact (sub_le_sub_right lo _).trans (sub_le_comm.mp gap)

#print axioms rates
#print axioms lower_le_pow
#print axioms checked
#print axioms price_bounds
#print axioms slot_bounds
end Bounds

open Bounds

/-- With a flat number of extra blocks charged once per whole wide scan,
the last integer charge that beats the strict scan is `allowance i`.
One more block reverses the comparison of actual expected prices. -/
theorem crossover {i c : Nat} (hi : i < 4) (hc : c < CountScreen.newCT i) :
    let r := blockRate BUDGET_SIGN
    let w := slotPrice r (matching i c) (broad i c) (wide.O i) 14
    let s := slotPrice r (matching i c) (narrow i c) (strict.O i) 14
    r ^ allowance i * w < s ∧ s < r ^ (allowance i + 1) * w := by
  obtain ⟨cw, cs, gw, gs, ha, nn, left, right⟩ := checked i hi
  obtain ⟨pw, ps⟩ := row_masses hi hc
  have em := matching_mass hi hc
  have incl := broad_subset i c
  obtain ⟨wl, wu⟩ := slot_bounds pw em incl (Bridge.gates_wide i hi) cw gw
  obtain ⟨sl, su⟩ := slot_bounds ps em ((hit_subset hi hc).1.trans incl)
    (Bridge.gates_strict i hi) cs gs
  have w0 := (Rat.cast_nonneg (K := ℝ)).mpr nn
  have low0 : 0 < low := by norm_num [low]
  have hp := (Rat.cast_le (K := ℝ)).mpr (pow_le_upper high (by norm_num [high])
    8 (allowance i) ((Nat.lt_succ_self _).trans ha))
  have lp := (Rat.cast_le (K := ℝ)).mpr (lower_le_pow low low0 8 (allowance i + 1) ha)
  have lt := (Rat.cast_lt (K := ℝ)).mpr left
  have gt := (Rat.cast_lt (K := ℝ)).mpr right
  push_cast at hp lp lt gt
  have r0 := zero_le_one.trans (blockRate_one BUDGET_SIGN)
  constructor
  · have b := (pow_le_pow_left₀ r0 rates.2 _).trans hp
    exact (mul_le_mul b wu (w0.trans wl) ((pow_nonneg r0 _).trans b)).trans_lt (lt.trans_le sl)
  · have b := lp.trans (pow_le_pow_left₀ (by norm_num [low]) rates.1 _)
    exact (su.trans_lt gt).trans_le (mul_le_mul b wl w0 (pow_nonneg r0 _))

/-- Both scans stop at a hit, the offer cap, or the 14th matched rejection.
The extra blocks are paid once per wide scan, including either exhaustion. -/
theorem surcharge_iff {i c : Nat} (hi : i < 4) (hc : c < CountScreen.newCT i) (extra : Nat) :
    let r := blockRate BUDGET_SIGN
    (𝔼 tape, r ^ (extra + spent (matching i c) (broad i c) (wide.O i) 14 tape)) <
      slotPrice r (matching i c) (narrow i c) (strict.O i) 14 ↔ extra ≤ allowance i := by
  dsimp only
  simp only [pow_add, ← mul_expect]
  obtain ⟨wins, loses⟩ := crossover hi hc
  have hr := blockRate_one BUDGET_SIGN
  have h0 : 0 ≤ slotPrice (blockRate BUDGET_SIGN) (matching i c) (broad i c) (wide.O i) 14 :=
    expect_nonneg (fun _ _ => pow_nonneg (zero_le_one.trans hr) _)
  constructor
  · intro h
    by_contra! more
    exact h.not_ge (loses.le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr more) h0))
  · intro fits
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr fits) h0).trans_lt wins

#print axioms crossover
#print axioms surcharge_iff
end Uniform2752.Offers
