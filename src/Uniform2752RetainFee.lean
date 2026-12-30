import Uniform2752RetainStructure

/-! RetainGrouped2752, "Contracting the price", step one: the installed cell `response` is a
nonnegative sum of fee times thermal bracket. The fee F(s,p,y) includes p! and excludes
(K-j)↓s; the bracket is the sleeper mix of the terminal price. All menu coefficients of the
shared library are nonnegative, so the `max 0` in `response` is inactive. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

/-- The rear count key of the terminal rule at h = j+b. -/
def limitOf (q h : ℕ) : ℕ := if h ≤ 5 then h else min q (Wide.History2754.Draws.blockLimit h)

/-- The fee vector F(s,p,y) of RetainDelta at front mask m, rear mask v and key h: it includes
p! and excludes (K-j)↓s and 2048^-p. -/
def fee (q : ℕ) (d : Fin 4) (m v : Mask) (K h s p y : ℕ) : ℚ :=
  (p.factorial : ℚ) * ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
    (sharedRaw.expand.P q d K m reg r * sharedRaw.expand.T q d (limitOf q h) v reg s r).coeff
      ((q+1)*p+y)

/-- The thermal bracket [(1+E)^(L-l) (1+4E)^(K-j-s+l) (1+8E)^(h-c) price(c,.)](y), in the
installed sleeper form. -/
def thermal (q K j b c p l s y : ℕ) : ℚ :=
  Signed.mix (PhysicalSum.ChainRim.Temperature.sleepers (j+b-c) (q-c-(p+s)) (K+b-c+l-s))
    (PhysicalSum.ChainRim.price c) y

theorem feature_coeff_nonneg (q : ℕ) (W : ℕ → ℕ → ℕ) (idx : ℕ → ℕ → ℕ) (B : ℕ → ℕ → ℚ)
    (hB : ∀ a e, 0 ≤ B a e) (k : ℕ) : 0 ≤ (feature q W idx B).coeff k := by
  unfold feature
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro e _
  split_ifs
  · exact mul_nonneg (hB a e) (Nat.cast_nonneg _)
  · exact le_rfl

theorem sharedP_nonneg (q : ℕ) (d : Fin 4) (n : ℕ) (m : Mask) (b : Region) (r k : ℕ) :
    0 ≤ (sharedRaw.expand.P q d n m b r).coeff k := by
  change 0 ≤ (leftFeature b q r (sharedRaw.F q d n m b.high)).coeff k
  exact feature_coeff_nonneg _ _ _ _
    (fun a e => div_nonneg (Nat.cast_nonneg _) (PhysicalSum.ChainRim.PackedRow.MenuDP.factorOk _ _).le) _

theorem sharedT_nonneg (q : ℕ) (d : Fin 4) (n : ℕ) (m : Mask) (b : Region) (s r k : ℕ) :
    0 ≤ (sharedRaw.expand.T q d n m b s r).coeff k := by
  change 0 ≤ (rightFeature b q s r (sharedRaw.G q (lateClass m n) m b.high s)).coeff k
  exact feature_coeff_nonneg _ _ _ _
    (fun a e => div_nonneg (Nat.cast_nonneg _) (PhysicalSum.ChainRim.PackedRow.MenuDP.factorOk _ _).le) _

theorem mul_coeff_nonneg (P T : ℚ[X]) (hP : ∀ k, 0 ≤ P.coeff k) (hT : ∀ k, 0 ≤ T.coeff k)
    (k : ℕ) : 0 ≤ (P*T).coeff k := by
  rw [coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hP _) (hT _)

theorem fee_nonneg (q : ℕ) (d : Fin 4) (m v : Mask) (K h s p y : ℕ) :
    0 ≤ fee q d m v K h s p y := by
  unfold fee
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun reg _ => sum_nonneg fun r _ => ?_)
  exact mul_coeff_nonneg _ _ (fun k => sharedP_nonneg _ _ _ _ _ _ k) (fun k => sharedT_nonneg _ _ _ _ _ _ _ k) _

theorem thermal_nonneg (q K j b c p l s y : ℕ) : 0 ≤ thermal q K j b c p l s y :=
  PhysicalSum.ChainRim.Temperature.sleepingNN ..

/-- `response` as the fee contraction of one cell. -/
theorem response_fee (q : ℕ) (d : Fin 4) (m v : Mask) (K j b c p l : ℕ) :
    response q d m v K j b c p l =
      ∑ s ∈ range (K-j+1), ∑ y ∈ range (q+1),
        ((K-j).descFactorial s : ℚ) * fee q d m v K (j+b) s p y *
          thermal q K j b c p l s y := by
  have inner : ∀ reg : Region, ∀ s r y,
      0 ≤ (sharedRaw.expand.P q d K m reg r *
          sharedRaw.expand.T q d (limitOf q (j+b)) v reg s r).coeff ((q+1)*p+y) *
        (((p.factorial * (K-j).descFactorial s : ℕ) : ℚ) * thermal q K j b c p l s y) :=
    fun reg s r y => mul_nonneg (mul_coeff_nonneg _ _ (fun k => sharedP_nonneg _ _ _ _ _ _ k) (fun k => sharedT_nonneg _ _ _ _ _ _ _ k) _)
      (mul_nonneg (Nat.cast_nonneg _) (thermal_nonneg ..))
  unfold response
  simp only []
  change max 0 (∑ reg ∈ ([.short,.early,.late] : List Region).toFinset,
    ∑ s ∈ range (K-j+1), ∑ r ∈ range (q+1), ∑ y ∈ range (q+1),
      (sharedRaw.expand.P q d K m reg r *
          sharedRaw.expand.T q d (limitOf q (j+b)) v reg s r).coeff ((q+1)*p+y) *
        (((p.factorial * (K-j).descFactorial s : ℕ) : ℚ) * thermal q K j b c p l s y)) = _
  rw [max_eq_right (sum_nonneg fun reg _ => sum_nonneg fun s _ => sum_nonneg fun r _ =>
    sum_nonneg fun y _ => inner reg s r y)]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [show ∀ f : Region → ℕ → ℕ → ℚ,
      (∑ reg ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
        ∑ y ∈ range (q+1), f reg r y) =
      ∑ y ∈ range (q+1), ∑ reg ∈ ([.short,.early,.late] : List Region).toFinset,
        ∑ r ∈ range (q+1), f reg r y from fun f => by
    have h1 : ∀ reg : Region, (∑ r ∈ range (q+1), ∑ y ∈ range (q+1), f reg r y) =
        ∑ y ∈ range (q+1), ∑ r ∈ range (q+1), f reg r y := fun reg => sum_comm
    rw [sum_congr rfl fun reg _ => h1 reg]
    exact sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [fee, mul_sum, sum_mul]
  refine sum_congr rfl fun reg _ => sum_congr rfl fun r _ => ?_
  push_cast
  ring

#print axioms response_fee

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
