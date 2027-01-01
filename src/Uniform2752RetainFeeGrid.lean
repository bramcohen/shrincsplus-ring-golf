import Uniform2752RetainFeeTickets

/-! Uniform2754WorkerThreeGroupedPair2752 §3, the fee grid, in parametric form. For any ticket
tables `TF` (front) and `TR` (rear) that dominate the installed ticket integers, the
contracted fees are at most a natural number over 2^(84q+11s): every front term is aligned to
2^(42q) and every rear term to 2^(42q+11s). `feeGrid` rounds that number up at any grid shift
g, which gives the integer fee f with `fee ≤ f / 2^g`. The ticket tables are parameters, so
closed-form or rounded upper bounds on `initialRows` / `finalRows` plug in directly. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

theorem factor_eq (n s : ℕ) : MenuDP.factor n s = (2:ℚ)^(42*n+11*s) := by
  unfold MenuDP.factor MenuDP.precision
  rw [pow_add, pow_mul, pow_mul]
  norm_num

/-- Front coefficient with a ticket table `T`, as in `frontInt` / `frontMaskInt`. -/
def frontQ (q : ℕ) (reg : Region) (r : ℕ) (T : ℕ → ℕ → ℕ) (i : ℕ) : ℚ :=
  ∑ a ∈ range (q+1), ∑ e ∈ range (a+1),
    if i = (q+1)*a+(e-r) then (T a e : ℚ) / MenuDP.factor a 0 * leftWeight reg r a e else 0

/-- Rear coefficient with a ticket table `T`, as in `rearInt` / `rearMaskInt`. -/
def rearQ (q : ℕ) (reg : Region) (s r : ℕ) (T : ℕ → ℕ → ℕ) (i : ℕ) : ℚ :=
  ∑ e ∈ range (q+1), ∑ j ∈ range (e+1),
    if i = (q+1)*(e-s-r)+j then (T e j : ℚ) / MenuDP.factor e s * rightWeight reg s r e j else 0

theorem frontInt_eq (q K : ℕ) (reg : Region) (r i : ℕ) :
    frontInt q K reg r i = frontQ q reg r (xMax q K reg.high) i := rfl

theorem rearInt_eq (q : ℕ) (reg : Region) (s r i : ℕ) :
    rearInt q reg s r i = rearQ q reg s r (zMax q reg.high s) i := rfl

theorem frontMaskInt_eq (q : ℕ) (d : Fin 4) (K : ℕ) (m : Mask) (reg : Region) (r i : ℕ) :
    frontMaskInt q d K m reg r i = frontQ q reg r (xClass q d K m reg.high) i := rfl

theorem rearMaskInt_eq (q n : ℕ) (v : Mask) (reg : Region) (s r i : ℕ) :
    rearMaskInt q n v reg s r i = rearQ q reg s r (zClass q (lateClass v n) v reg.high s) i := rfl

/-- Front numerator at the common shift 42q. -/
def frontNum (q : ℕ) (reg : Region) (r : ℕ) (T : ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ a ∈ range (q+1), ∑ e ∈ range (a+1),
    if i = (q+1)*a+(e-r) then T a e * leftWeight reg r a e * 2^(42*(q-a)) else 0

/-- Rear numerator at the common shift 42q+11s. -/
def rearNum (q : ℕ) (reg : Region) (s r : ℕ) (T : ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ e ∈ range (q+1), ∑ j ∈ range (e+1),
    if i = (q+1)*(e-s-r)+j then T e j * rightWeight reg s r e j * 2^(42*(q-e)) else 0

theorem frontQ_nonneg (q : ℕ) (reg : Region) (r : ℕ) (T : ℕ → ℕ → ℕ) (i : ℕ) :
    0 ≤ frontQ q reg r T i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (factorOk _ _).le) (Nat.cast_nonneg _)
    · exact le_rfl

theorem rearQ_nonneg (q : ℕ) (reg : Region) (s r : ℕ) (T : ℕ → ℕ → ℕ) (i : ℕ) :
    0 ≤ rearQ q reg s r T i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (factorOk _ _).le) (Nat.cast_nonneg _)
    · exact le_rfl

theorem frontQ_le (q : ℕ) (reg : Region) (r : ℕ) {T T' : ℕ → ℕ → ℕ}
    (h : ∀ a ≤ q, ∀ e ≤ a, T a e ≤ T' a e) (i : ℕ) :
    frontQ q reg r T i ≤ (frontNum q reg r T' i : ℚ) / 2^(42*q) := by
  unfold frontQ frontNum
  push_cast
  rw [Finset.sum_div]
  refine sum_le_sum fun a ha => ?_
  rw [Finset.sum_div]
  refine sum_le_sum fun e he => ?_
  have ha' := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have he' := Nat.lt_succ_iff.mp (mem_range.mp he)
  split_ifs
  · rw [factor_eq, mul_zero, add_zero]
    have hq : (2:ℚ)^(42*q) = 2^(42*(q-a)) * 2^(42*a) := by
      rw [← pow_add]; congr 1; omega
    rw [hq]
    have hT : (T a e : ℚ) ≤ T' a e := by exact_mod_cast h a ha' e he'
    have hp : (0:ℚ) < 2^(42*(q-a)) := by positivity
    have hp' : (0:ℚ) < 2^(42*a) := by positivity
    rw [show (T' a e : ℚ) * leftWeight reg r a e * 2^(42*(q-a)) / (2^(42*(q-a)) * 2^(42*a)) =
      (T' a e : ℚ) / 2^(42*a) * leftWeight reg r a e by field_simp]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT hp'.le) (Nat.cast_nonneg _)
  · simp

theorem rearQ_le (q : ℕ) (reg : Region) (s r : ℕ) {T T' : ℕ → ℕ → ℕ}
    (h : ∀ e ≤ q, ∀ j ≤ e, T e j ≤ T' e j) (i : ℕ) :
    rearQ q reg s r T i ≤ (rearNum q reg s r T' i : ℚ) / 2^(42*q+11*s) := by
  unfold rearQ rearNum
  push_cast
  rw [Finset.sum_div]
  refine sum_le_sum fun e he => ?_
  rw [Finset.sum_div]
  refine sum_le_sum fun j hj => ?_
  have he' := Nat.lt_succ_iff.mp (mem_range.mp he)
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  split_ifs
  · rw [factor_eq]
    have hq : (2:ℚ)^(42*q+11*s) = 2^(42*(q-e)) * 2^(42*e+11*s) := by
      rw [← pow_add]; congr 1; omega
    rw [hq]
    have hT : (T e j : ℚ) ≤ T' e j := by exact_mod_cast h e he' j hj'
    have hp : (0:ℚ) < 2^(42*(q-e)) := by positivity
    have hp' : (0:ℚ) < 2^(42*e+11*s) := by positivity
    rw [show (T' e j : ℚ) * rightWeight reg s r e j * 2^(42*(q-e)) / (2^(42*(q-e)) * 2^(42*e+11*s)) =
      (T' e j : ℚ) / 2^(42*e+11*s) * rightWeight reg s r e j by field_simp]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT hp'.le) (Nat.cast_nonneg _)
  · simp

/-- The fee numerator over 2^(84q+11s), for front tables `TF reg` and rear tables `TR reg`. -/
def feeNum (q : ℕ) (TF TR : Region → ℕ → ℕ → ℕ) (s p y : ℕ) : ℕ :=
  p.factorial * ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
    ∑ x ∈ antidiagonal ((q+1)*p+y), frontNum q reg r (TF reg) x.1 * rearNum q reg s r (TR reg) x.2

/-- The generic contracted fee bound. -/
theorem fee_le_num (q : ℕ) {TF TF' TR TR' : Region → ℕ → ℕ → ℕ}
    (hF : ∀ reg, ∀ a ≤ q, ∀ e ≤ a, TF reg a e ≤ TF' reg a e)
    (hR : ∀ reg, ∀ e ≤ q, ∀ j ≤ e, TR reg e j ≤ TR' reg e j) (s p y : ℕ) :
    (p.factorial : ℚ) * ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
      ∑ x ∈ antidiagonal ((q+1)*p+y), frontQ q reg r (TF reg) x.1 * rearQ q reg s r (TR reg) x.2
    ≤ (feeNum q TF' TR' s p y : ℚ) / 2^(84*q+11*s) := by
  unfold feeNum
  push_cast
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_div]
  refine sum_le_sum fun reg _ => ?_
  rw [Finset.sum_div]
  refine sum_le_sum fun r _ => ?_
  rw [Finset.sum_div]
  refine sum_le_sum fun x _ => ?_
  have e2 : (2:ℚ)^(84*q+11*s) = 2^(42*q) * 2^(42*q+11*s) := by
    rw [← pow_add]; congr 1; omega
  rw [e2, mul_div_mul_comm]
  exact mul_le_mul (frontQ_le q reg r (hF reg) _) (rearQ_le q reg s r (hR reg) _)
    (rearQ_nonneg ..) (div_nonneg (Nat.cast_nonneg _) (by positivity))

theorem feeInt_le_num (q K : ℕ) {TF TR : Region → ℕ → ℕ → ℕ}
    (hF : ∀ reg, ∀ a ≤ q, ∀ e ≤ a, xMax q K reg.high a e ≤ TF reg a e)
    (hR : ∀ reg (s : ℕ), ∀ e ≤ q, ∀ j ≤ e, zMax q reg.high s e j ≤ TR reg e j) (s p y : ℕ) :
    feeInt q K s p y ≤ (feeNum q TF TR s p y : ℚ) / 2^(84*q+11*s) :=
  fee_le_num q (TF := fun reg => xMax q K reg.high) (TR := fun reg => zMax q reg.high s) hF
    (fun reg => hR reg s) s p y

theorem feeFineInt_le_num (q : ℕ) (d : Fin 4) (m v : Mask) (K h : ℕ) {TF TR : Region → ℕ → ℕ → ℕ}
    (hF : ∀ reg, ∀ a ≤ q, ∀ e ≤ a, xClass q d K m reg.high a e ≤ TF reg a e)
    (s : ℕ)
    (hR : ∀ reg, ∀ e ≤ q, ∀ j ≤ e,
      zClass q (lateClass v (limitOf q h)) v reg.high s e j ≤ TR reg e j) (p y : ℕ) :
    feeFineInt q d m v K h s p y ≤ (feeNum q TF TR s p y : ℚ) / 2^(84*q+11*s) :=
  fee_le_num q (TF := fun reg => xClass q d K m reg.high)
    (TR := fun reg => zClass q (lateClass v (limitOf q h)) v reg.high s) hF hR s p y

/-- The empty-rear fee numerator over 2^(42q). -/
def feeUnitNum (q : ℕ) (TF : Region → ℕ → ℕ → ℕ) (s p y : ℕ) : ℕ :=
  if s = 0 then p.factorial *
    ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset,
      (if reg.right 0 then frontNum q reg 0 (TF reg) ((q+1)*p+y) else 0)
  else 0

theorem feeUnitInt_le_num (q K : ℕ) {TF : Region → ℕ → ℕ → ℕ}
    (hF : ∀ reg, ∀ a ≤ q, ∀ e ≤ a, xMax q K reg.high a e ≤ TF reg a e) (s p y : ℕ) :
    feeUnitInt q K s p y ≤ (feeUnitNum q TF s p y : ℚ) / 2^(42*q) := by
  unfold feeUnitInt feeUnitNum
  split_ifs
  · push_cast
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.sum_div]
    refine sum_le_sum fun reg _ => ?_
    split_ifs
    · exact frontQ_le q reg 0 (hF reg) _
    · simp
  · simp

/-- The integer fee on a grid of shift g: the numerator over 2^D rounded up at 2^g. -/
def feeGrid (N D g : ℕ) : ℕ := (N * 2^g + (2^D - 1)) / 2^D

theorem le_feeGrid (N D g : ℕ) : (N : ℚ) / 2^D ≤ (feeGrid N D g : ℚ) / 2^g := by
  have hD : 0 < 2^D := by positivity
  have key : N * 2^g ≤ 2^D * feeGrid N D g := by
    unfold feeGrid
    generalize 2^D = M at *
    have h1 := Nat.div_add_mod (N * 2^g + (M-1)) M
    have h2 := Nat.mod_lt (N * 2^g + (M-1)) hD
    generalize (N * 2^g + (M-1)) / M = Q at *
    generalize (N * 2^g + (M-1)) % M = R at *
    generalize M * Q = P at *
    omega
  have key' : (N : ℚ) * 2^g ≤ 2^D * feeGrid N D g := by exact_mod_cast key
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

#print axioms fee_le_num
#print axioms feeInt_le_num
#print axioms feeFineInt_le_num
#print axioms feeUnitInt_le_num
#print axioms le_feeGrid

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
