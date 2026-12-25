import Uniform2754FinalWeak
import Uniform2752FinalPInterval
/-! Statement and proofs; built by the lead before landing.

Scan-point-parametric weak-tail steps for checklist 2.4.1: `smallerNew` (`ratio^94 * (1/2/scaled P) + tail <= 2/scaled P`),
`two_div_le` and `early_limit` (the early charge is at most `q * (1/10/2^127)`), each stated for a scan point `P`
(a `DigestP.Point`) with `InScanH H P`, i.e. `Klo <= P.K <= H`. The scan point `P` and the upper end `H` are parameters;
the `K = 5713` instance is a corollary in this file (`smallerNew_5713`, `early_limit_5713`).

Hypotheses that remain: `EndSmaller H`, the endpoint check for `smallerNew` at the upper end `H` (decidable arithmetic in
the reference acceptance `a0` only); `end_smaller_5713 : EndSmaller 5713` proves it in this file by `decide +kernel`.
The checks `end_small` and `end_fee` do not mention `H` and are proved here. Literals that are not functions of `K`:
the reference point `4379` (via `a0`), `94`, `17`, `9`, `16`, `2^48`, `2^40`, `2^127`, `2^344`, `2^367`.

Joint satisfiability: `EndSmaller 5713` is proved, so the hypotheses of every theorem are inhabited at `H = 5713`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open Final2754
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Short2755.Primary.RootGame.Alias29.External.Wide

open _root_.Uniform2754.Calls.DigestP (acceptance)

/-- Endpoint check for `smallerNew` at the upper end `H`, about the reference acceptance only. -/
abbrev EndSmaller (H : ℕ) : Prop :=
  Weak.ratio^94/2 + (((H:ℚ)/4379) * a0 * 2^127) * Weak.tail ≤ 2

theorem end_smaller_5713 : EndSmaller 5713 := by
  unfold EndSmaller
  decide +kernel

theorem smallerNew {H : ℕ} (hE : EndSmaller H) (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P) :
    Weak.ratio^94 * (1/2/scaled P) + Weak.tail ≤ 2/scaled P := by
  have hs := scaled_pos P
  have h1 : scaled P ≤ ((H:ℚ)/4379) * a0 * 2^127 := by
    unfold scaled
    exact mul_le_mul_of_nonneg_right (acc_le P hK) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right h1 tail_nn
  have key : Weak.ratio^94 * (1/2/scaled P) + Weak.tail =
      (Weak.ratio^94/2 + scaled P * Weak.tail) / scaled P := by
    have hne := hs.ne'
    first
      | (field_simp; ring)
      | field_simp
  rw [key, div_le_div_iff₀ hs hs]
  exact mul_le_mul_of_nonneg_right (by linarith only [hE, h2]) hs.le

/-- `2/scaled` is largest at the reference acceptance. -/
theorem two_div_le {H : ℕ} (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P) :
    2/scaled P ≤ 2/(a0*2^127) := by
  have h0 : 0 < a0*2^127 := by have := a0_pos; positivity
  have hle := acc_ge P hK
  rw [div_le_div_iff₀ (scaled_pos P) h0]
  unfold scaled
  nlinarith [hle]

/-- Endpoint check for the small term of `early_limit`. -/
theorem end_small : 16 * (9 * 17 * (2/(a0*2^127)) / Weak.Nmax) + 1/2^344 ≤ (1/10/2^127:ℚ) := by
  decide +kernel

/-- Endpoint check for the fee term of `early_limit`, one row at a time. -/
theorem end_fee (w : Row) (h : w ∈ tightTable) :
    1/2^367 + 2*(w.cap:ℚ)*(2/(a0*2^127)) ≤ (max w.lo (2^48):ℕ)*(1/10/2^127:ℚ) := by
  simp [tightTable] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem early_limit {H : ℕ} (hE : EndSmaller H) (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScanH H P)
    (a : SetData) (base : Clean P) (q : ℕ) (low : 1 ≤ q)
    (w : Row) (hw : q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) :
    earlyCharge a q w ≤ q*(1/10/2^127) := by
  have sm := smallerNew hE P hK
  have tw := two_div_le P hK
  unfold earlyCharge
  split
  · have cq : (1:ℚ) ≤ q := by exact_mod_cast low
    have bound : (min q (2^40)+8:ℕ) ≤ 9*q := by omega
    have e := (thin a (min q (2^40)+8) Weak.Nmax (by unfold Weak.Nmax;omega) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((tilted P a base le_rfl).trans sm) (by positivity))
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℚ) |>.mpr bound) (by norm_num : (0:ℚ) ≤ 17))
      (by have := scaled_pos P; positivity : (0:ℚ) ≤ 2/scaled P)
    have e' := e.trans z
    rw [Nat.cast_mul,Nat.cast_ofNat] at e'
    have f : mean a (min q (2^40)+8) ≤ q * (9 * 17 * (2/scaled P) / Weak.Nmax) := by
      rw [←mul_div_assoc,le_div_iff₀ (by decide +kernel : (0:ℚ)<Weak.Nmax)]
      linarith only [e']
    have hN : (0:ℚ) < Weak.Nmax := by decide +kernel
    have c : 16 * (9 * 17 * (2/scaled P) / Weak.Nmax) + 1/2^344 ≤ (1/10/2^127:ℚ) := by
      have g : 9 * 17 * (2/scaled P) / Weak.Nmax ≤ 9 * 17 * (2/(a0*2^127)) / Weak.Nmax := by
        gcongr
      linarith only [g, end_small]
    linarith only [f,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg q),cq]
  · rename_i big
    obtain ⟨h,lo⟩ := hw (by omega)
    have cap := (PrefixMean.numeric w h).1
    have lim := (tilted P a base (show min q (2^40)+w.cap ≤ Weak.Nmax by unfold Weak.Nmax;omega)).trans sm
    have fee : 1/2^367 + 2*(w.cap:ℚ)*(2/scaled P) ≤ (max w.lo (2^48):ℕ)*(1/10/2^127:ℚ) :=
      le_trans (by
        have := mul_le_mul_of_nonneg_left tw (by positivity : (0:ℚ) ≤ 2*(w.cap:ℚ))
        linarith only [this]) (end_fee w h)
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left lim (by positivity))).trans
      (fee.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num)))

/-- The `K = 5713` instance of `smallerNew`. -/
theorem smallerNew_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P) :
    Weak.ratio^94 * (1/2/scaled P) + Weak.tail ≤ 2/scaled P :=
  smallerNew end_smaller_5713 P hK

/-- The `K = 5713` instance of `early_limit`. -/
theorem early_limit_5713 (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P)
    (a : SetData) (base : Clean P) (q : ℕ) (low : 1 ≤ q)
    (w : Row) (hw : q > 2^48 → w ∈ tightTable ∧ w.lo ≤ q) :
    earlyCharge a q w ≤ q*(1/10/2^127) :=
  early_limit end_smaller_5713 P hK a base q low w hw

#print axioms end_smaller_5713
#print axioms smallerNew
#print axioms early_limit
#print axioms smallerNew_5713
#print axioms early_limit_5713
end
end Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
