import Uniform2754HighLoadCarrierRolled
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000


/-! Relative error of date-dependent carrier caps. The seed is exact at 36.
A completed roll may spend a factor 1003/1000 on its coefficients and
65/64 on upward rounding. The final projection has a separate 2049/2048
allowance. -/
namespace Coins.Account.CarrierDated
open Rolling CarrierRolled

def factor : ℚ := 1003/1000 * (65/64)

def roundUp (u x : ℚ) : ℚ := ⌈x / u⌉₊ * u

theorem round_bounds {u x : ℚ} (hu : 0 < u) (hx : 0 ≤ x) :
    x ≤ roundUp u x ∧ roundUp u x ≤ x + u := by
  unfold roundUp
  constructor
  · exact (div_le_iff₀ hu).mp (Nat.le_ceil _)
  · have h := Nat.ceil_lt_add_one (div_nonneg hx hu.le)
    have t := mul_le_mul_of_nonneg_right h.le hu.le
    rwa [add_mul,div_mul_cancel₀ _ hu.ne',one_mul] at t

theorem seven_bits {u x : ℚ} (hu : 0 < u) (h : 64*u ≤ x) :
    x ≤ roundUp u x ∧ roundUp u x ≤ 65/64*x := by
  obtain ⟨a,b⟩ := round_bounds hu (show 0 ≤ x by linarith)
  exact ⟨a,by linarith⟩

theorem twelve_bits {u x : ℚ} (hu : 0 < u) (h : 2048*u ≤ x) :
    x ≤ roundUp u x ∧ roundUp u x ≤ 2049/2048*x := by
  obtain ⟨a,b⟩ := round_bounds hu (show 0 ≤ x by linarith)
  exact ⟨a,by linarith⟩

theorem roll_scale (S : Rolling.Step) (T : Table) (c : ℚ) (z : Census) :
    Rolling.roll S (fun p => c * T p) z = c * Rolling.roll S T z := by
  simp only [Rolling.roll,mul_sum,mul_assoc]


/-- A coefficient comparison and a rounded output check imply the local cap.
The terminal and the continuation are shared between the two evaluations. -/
theorem local_cap (S : Rolling.Step) {F : Table} (nn : good F) (z : Census)
    (a : Census → ℚ) (coeff : ∀ p ∈ S.source,
      Rolling.entry S p z ≤ a p ∧ a p ≤ 1003/1000 * Rolling.entry S p z)
    {v : ℚ} (lower : (∑ p ∈ S.source, F p * a p) ≤ v)
    (upper : v ≤ 65/64 * ∑ p ∈ S.source, F p * a p) :
    Rolling.roll S F z ≤ v ∧ v ≤ factor * Rolling.roll S F z := by
  constructor
  · exact le_trans (sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_left (coeff p hp).1 (nn p)) lower
  · refine upper.trans ?_
    rw [factor,mul_comm (1003/1000 : ℚ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Rolling.roll,mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (coeff p hp).2 (nn p)

/-- Local checks only apply to aligned dates at or above the earliest booked start. -/
structure Caps (L : ℕ → Rolling.Step) (T : ℕ → Table) : Prop where
  seed : T 36 = endTable
  step : ∀ d, 16 ≤ d → d < 36 → d % 4 = 0 → ∀ z,
    Rolling.roll (L d) (T (d+4)) z ≤ T d z ∧
    T d z ≤ factor * Rolling.roll (L d) (T (d+4)) z

variable {L : ℕ → Rolling.Step} {T : ℕ → Table}

theorem Caps.compare (h : Caps L T) (k d : ℕ) (hd : 16 ≤ d) (date : d + 4*k = 36)
    (z : Census) : rolled L d z ≤ T d z ∧ T d z ≤ factor^k * rolled L d z := by
  induction k generalizing d z with
  | zero =>
    have e : d = 36 := by omega
    simp [e,h.seed,rolledEnd]
  | succ k ih =>
    have lt : d < 36 := by omega
    have a := h.step d hd lt (by omega) z
    have b := ih (d+4) (by omega) (by omega)
    rw [rolledStep L lt]
    constructor
    · exact (rollMono _ _ (fun p _ _ => (b p).1)).trans a.1
    · refine a.2.trans ?_
      rw [pow_succ',mul_assoc,← roll_scale (L d) (rolled L (d+4)) (factor^k) z]
      exact mul_le_mul_of_nonneg_left (rollMono _ _ (fun p _ _ => (b p).2))
        (show 0 ≤ factor by norm_num [factor])

theorem budget {k : ℕ} (hk : k ≤ 5) : 2049/2048 * factor^k ≤ 11/10 := by
  interval_cases k <;> norm_num [factor]

/-- Any nonnegative linear combination, including the census projection
with weights 1/k!, inherits the pointwise error factor. -/
theorem Caps.project (h : Caps L T) {d : ℕ} (lo : 16 ≤ d) (hi : d ≤ 36) (align : d % 4 = 0)
    {I : Type} (S : Finset I) (state : I → Census) (w : I → ℚ)
    (nn : ∀ i ∈ S, 0 ≤ w i) {v : ℚ}
    (upper : v ≤ 2049/2048 * ∑ i ∈ S, w i * T d (state i)) :
    v ≤ 11/10 * ∑ i ∈ S, w i * rolled L d (state i) := by
  let k := (36-d)/4
  have bound := h.compare k d lo (by unfold k; omega)
  refine upper.trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i m => ?_
  calc
    _ ≤ 2049/2048 * (w i * (factor^k * rolled L d (state i))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound _).2 (nn i m)) (by norm_num)
    _ = (2049/2048 * factor^k) * (w i * rolled L d (state i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (budget (by unfold k; omega))
      (mul_nonneg (nn i m) (rolledGood L d _))

#print axioms Caps.project
end Coins.Account.CarrierDated
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
