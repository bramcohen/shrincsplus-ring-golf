import Uniform2754OrdinaryHistoryArrivalLift
import Uniform2754OrdinaryHistoryArrivalRoll
import Uniform2754OrdinaryHistoryPremiumJoint
import Uniform2754OrdinaryHistoryPremiumPlain
import Uniform2754OrdinaryHistoryScalarExit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status}
    {m : Mask} {C : RowCost H}

theorem avgOne {A : Type} [Fintype A] {f : A → ℚ} (le : ∀ a,f a ≤ 1) :
    avg f ≤ 1 := by
  apply (avgMono le).trans
  cases isEmpty_or_nonempty A with
  | inl h => simp [avg]
  | inr h => exact (avgConst _).le

theorem suffixOne (d : Fin 4) (w : Path) (m : Mask) (a : H → Path) :
    verifiedSuffix d w m a ≤ 1 := by
  unfold verifiedSuffix
  split
  · apply avgOne
    intro r
    unfold Partial.later
    apply avgOne
    intro c
    apply avgOne
    intro t
    unfold Masks.ind
    split <;> norm_num
  norm_num

def limitedRow (C : RowCost H) : RowCost H :=
  fun m g r b => min (C m g r b) 1

theorem unitRows {k : Fin 3} {n : ℕ} {d : Fin 4} {C : RowCost (Fin n)}
    (low : RowBound k n d C) : RowBound k n d (limitedRow C) := by
  intro c m S M g old r V A prior sv nv mv mid b avail Z N sz nz mz nx
  have hu := widthOK k
  have hw : ((routeOf k c).site 0).val < Event.width k := c.1.isLt
  have nn : 0 ≤ ∏ j,N j := prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (totalHistory hu hw (nx j))
  unfold limitedRow
  rw [mul_min_of_nonneg _ _ nn,mul_one]
  apply le_min (low c m S M g old r V A prior sv nv mv mid b avail Z N sz nz mz nx)
  apply le_trans (sum_le_sum fun _ _ => suffixOne ..)
  rw [sum_const,nsmul_eq_mul,mul_one,Fintype.card_piFinset,Nat.cast_prod]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => totalHistory hu hw (nx j))

omit [DecidableEq H] [Fintype H] in
theorem limitedLow (p : ∀ m g r b,0 ≤ C m g r b) :
    ∀ m g r b,0 ≤ limitedRow C m g r b := by
  intro m g r b
  exact le_min (p ..) zero_le_one

theorem unitTotal (hu : Width u) (h : domain 8 g) (hq : Fintype.card H ≤ 28)
    {F : (H → Run) → ℚ} (cap : ∀ r ∈ available u 8 g,F r ≤ 1) :
    totalFee u 8 g F ≤ 3 := by
  apply (plainBound (k:=0) hu h (z:=1) (by norm_num) zero_le_one cap).trans
  have e : (1+(1:ℚ)/32)^Fintype.card H ≤ 3 :=
    (pow_le_pow_right₀ (by norm_num) hq).trans (by norm_num)
  have p : plainKeep u 8 0 g F = 0 := by simp [plainKeep]
  simpa only [p,zero_add,one_pow,div_one,one_mul] using e

def err (k : ℕ) (z : ℚ) := ((1+z/128)^28 * 64)/z^k

theorem errPos {k : ℕ} {z : ℚ} (hz : 1 ≤ z) : 0 ≤ err k z := by
  have : 0 ≤ z := by linarith
  unfold err
  positivity

theorem err26 : err 26 1664 ≤ 15/10^51 := by norm_num [err]
theorem err27 : err 27 3456 ≤ 61/10^55 := by norm_num [err]
#print axioms unitRows
#print axioms unitTotal
#print axioms err26
#print axioms err27
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
