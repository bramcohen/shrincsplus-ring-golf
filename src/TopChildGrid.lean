import TopReadRate
import Uniform2752ReusePrefixFee

/-! Numerical certificates for the HT3 alternating scans below the root.
Each grid pays one block for the entry and reserves another for the
variable part of the child's price. The intercept covers the overshoot
in the number of matches as well as the line majorizing the grid. -/

namespace Uniform2752.Top.Child
open ShrincsGolf Alias29.Contest RootRead Reuse
open Uniform2753.CountScreen.Rates (powUpper pow_le_upper)
open Finset BigOperators ShrincsGolfCandidate.Match
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
noncomputable section

def grid (l : Line) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | i, u, n+1 => Nat.ble (u*l.scale) (l.intercept+l.slope*pairs i) &&
    grid l (i+1) (up u once) n

def line (m d a b : ℕ) : Line := ⟨(a-d*b)*m, b, m⟩

def rate (a b n : ℕ) : Prop :=
  powUpper ((a:ℚ)/b) 19 BUDGET_KEYGEN ≤ 2^(16*n)

structure Paid (m C q : ℕ) : Prop where
  proof : ∃ k d a b : ℕ, Reuse.fits 1 m C k d = true ∧ 0 < a ∧ d*b ≤ a ∧
    rate a scale q ∧ rate (a+b) a 1 ∧ grid (line m d a b) 0 (scale+1) (C+C+1) = true

theorem row256 : Paid 256 1492 1053 := by
  refine ⟨13,14,18999888862332559360,533109515174202,?_⟩
  unfold rate
  decide +kernel

theorem row128 : Paid 128 543 526 := by
  refine ⟨10,10,18721011005365641216,525284604186686,?_⟩
  unfold rate
  decide +kernel

theorem row56 : Paid 56 263 235 := by
  refine ⟨10,10,18568777662584905728,521013155856055,?_⟩
  unfold rate
  decide +kernel

theorem row32 : Paid 32 180 140 := by
  refine ⟨11,11,18519348014380089344,519626231122935,?_⟩
  unfold rate
  decide +kernel

theorem row16 : Paid 16 144 80 := by
  refine ⟨15,15,18488197106349932544,518752181511512,?_⟩
  unfold rate
  decide +kernel

theorem row16Deep : Paid 16 140 80 := by
  refine ⟨14,15,18488197106349932544,518752181511512,?_⟩
  unfold rate
  decide +kernel

private theorem rate_le {a b n : ℕ} (h : rate a b n) : (a:ℝ)/b ≤ z^n := by
  have pos := zero_le_one.trans RootRead.one_le
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : BUDGET_KEYGEN ≠ 0),
    key_power]
  have hu := (Rat.cast_le (K := ℝ)).mpr
    ((pow_le_upper _ (by positivity) _ _ (by decide : BUDGET_KEYGEN < 2^19)).trans h)
  push_cast at hu
  exact hu

/-- Start each grid one fixed-point unit above 1. This pays for the
small change of measure on raw words at modulus 56. -/
def margin : ℝ := ((scale+1 : ℕ) : ℝ) / scale

theorem margin_ge : 1 ≤ margin :=
  (le_div_iff₀ positive).mpr (by push_cast; linarith)

private theorem grid_le {l : Line} (pos : 0 < l.scale) {i u n : ℕ}
    (h : grid l i u n = true) (init : margin * (z^2)^i ≤ (u:ℝ)/scale)
    (j : ℕ) (lo : i ≤ j) (hi : j < i+n) :
    margin * (z^2)^j ≤ l.f scale (pairs j) := by
  induction n generalizing i u with
  | zero => omega
  | succ n ih =>
    rw [grid, Bool.and_eq_true] at h
    by_cases e : i = j
    · subst j
      have hl : (u:ℝ)*l.scale ≤ (l.intercept:ℝ) + l.slope*pairs i := by
        exact_mod_cast Nat.le_of_ble_eq_true h.1
      have sp := positive
      have lp : 0 < (l.scale:ℝ) := by exact_mod_cast pos
      refine init.trans ?_
      unfold Line.f
      field_simp
      linarith only [hl]
    · refine ih h.2 ?_ (by omega) (by omega)
      rw [pow_succ, ← mul_assoc]
      exact (mul_le_mul init z_squared (sq_nonneg z)
        (div_nonneg (Nat.cast_nonneg _) positive.le)).trans (up_le u once)

private theorem bill {m d a b q t : ℕ} (hm : 0 < m) (ha : 0 < a)
    (hd : d*b ≤ a) (cost : rate a scale q) (slope : rate (a+b) a 1)
    {x : ℝ} (hx : x ≤ (t:ℝ)+d) :
    (line m d a b).f scale (m*x) ≤ z^(q+t) := by
  have sp := positive
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have ap : (0:ℝ) < a := by exact_mod_cast ha
  have inc := rate_le slope
  rw [Nat.cast_add, pow_one, add_div, div_self ap.ne'] at inc
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul (rate_le cost)
    ((one_add_mul_le_pow (show -2 ≤ (b:ℝ)/a by
      linarith only [div_nonneg (Nat.cast_nonneg b) ap.le]) t).trans
      (pow_le_pow_left₀ (by positivity) inc _)) (by positivity)
      (pow_nonneg (zero_le_one.trans RootRead.one_le) q))
  simp only [line, Line.f, Nat.cast_mul, Nat.cast_sub hd]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg b)]

variable {m C q : ℕ} [NeZero m]

theorem Paid.reserve (paid : Paid m C q) (hc : 0 < C) {t : ℕ} (ht : 0 < t) :
    margin * (𝔼 h : Tape C (Fin m), z ^ (2 * reach h t)) ≤ z^(q+t) := by
  rw [mul_expect]
  rcases paid.proof with ⟨k,d,a,b,ok,ha,hd,cost,slope,checked⟩
  have hm := NeZero.pos m
  have hs : 0 < scale := by decide
  have work := overhead_ok hm (by decide : 0 < 1) ok ht
  rw [Nat.cast_one, div_one] at work
  refine (envelope (b := k) scale hs hc ht (line m d a b) hm
    (fun i => margin * z ^ (2*i)) ?_).trans (bill hm ha hd cost slope work)
  intro i _ hi
  rw [pow_mul]
  exact grid_le hm checked (by rw [pow_zero, mul_one]; exact le_rfl) i (by omega) (by omega)

/-- A bound for the full alternating stopping law on uniform residue
tapes. No conditioning on reaching the requested number of matches. -/
theorem Paid.moment (paid : Paid m C q) (hc : 0 < C) (t : ℕ) :
    (𝔼 h : Tape C (Fin m), z ^ (2 * reach h t)) ≤ z^(q+t) := by
  by_cases ht : 0 < t
  · exact le_trans (le_mul_of_one_le_left
      (expect_nonneg fun _ _ => pow_nonneg (zero_le_one.trans RootRead.one_le) _) margin_ge)
      (paid.reserve hc ht)
  · have he : t = 0 := by omega
    subst t
    simp [reach, tauH]
    exact one_le_pow₀ RootRead.one_le

#print axioms row256
#print axioms row128
#print axioms row56
#print axioms row32
#print axioms row16
#print axioms row16Deep
#print axioms Paid.reserve
#print axioms Paid.moment
end
end Uniform2752.Top.Child
