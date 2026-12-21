import Uniform2754ChainRadiusProofJointShiftLightSixFees

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws

/-- For six through ten occupied slots the compressed cell rounds its
    limit up to min q 10. The population constraint is on the original
    number of occupied slots, before rounding. -/
def menuLimit (q on : ℕ) := if on ≤ 5 then on else min q (blockLimit on)

def RoundedMenuBound (q r b : ℕ) (d : Fin 4) (m : Mask) (G : GroupPrice) :=
  ∀ (v : Mask) (on D j a : ℕ), on+r+D ≤ q → 2 ≤ D → D ≤ b → D+a ≤ q → j ≤ q →
    groupQuote r q d b (menuLimit q on) m v D j a ≤ G v.card D j a

theorem roundedMenuBound_of_small {q r b : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (bound : MenuBound q r b d m G) (hq : q ≤ 7) : RoundedMenuBound q r b d m G := by
  intro v on D j a cap low budget ex hj
  unfold menuLimit
  rw [if_pos (show on ≤ 5 by omega)]
  exact bound v on D j a (by omega) low budget ex hj

private theorem roundedRowLe {q r b : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (bound : RoundedMenuBound q r b d m G) (z : Cell) (v : Mask) (D k on : ℕ)
    (eq : z.limit = menuLimit q on) (cap : on+r+D ≤ q)
    (low : 2 ≤ D) (budget : D≤b) (ex : D+z.ctx.extra ≤ q) :
    (if r=0 then directRow z q d b m v D k else directRowG r z q d b m v D k)
      ≤ menuRow q G z v.card D k := by
  simp only [directRow,directRowG,dotDigit,dotDigitG,menuRow,sumTo_eq]
  by_cases hr : r=0 <;> simp only [hr,if_true,if_false] <;>
    refine sum_le_sum fun a ha => sum_le_sum fun j hj => ?_
  all_goals
    rw [mem_range] at ha hj
    have h := bound v on D j a cap low budget (by omega) (by omega)
    rw [← eq] at h
    simp only [groupQuote,hr,if_true,if_false] at h
    split
    · next e => rw [e] at h; simp [Nat.eq_zero_of_le_zero h]
    iterate 3 apply Nat.mul_le_mul_right
    exact h

theorem roundedMenuFeeBound {q r b : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (bound : RoundedMenuBound q r b d m G) (s A p t : ℕ) (a : Bool) (D k : ℕ)
    (hs : s+r+b ≤ q) (low : 2≤D) (budget : D+p ≤ b) :
    quoteFees gridUnit q d m r b s A p t a D k ≤ menuFee q r b s A G p t a D k := by
  rw [quoteFeesEq]
  unfold cubeFees menuFee
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  simp only [cubeTable,menuTable,sumTo_eq,multiplyEq]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
  exact roundedRowLe bound (neutral q d s r b A p t j) v D k (q-(q-s-p)) rfl
    (by omega) low (by omega) (by change D+(q-s-p-(b-p)) ≤ q; omega)

namespace SmallLane

theorem priceBound28 {q r : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (w : Window) (bound : RoundedMenuBound q r (q-w.k) d m G)
    (front : emptyFront r q d (q-w.k) m 1)
    (s : ℕ) (ok : s+r ≤ w.k) (hw : w.k≤q) (hq : q≤28) :
    cached gridUnit q d w s m r ≤ price q r (q-w.k) s w.x G := by
  refine (quoted _ _ _ _ _ _ _ _ front).trans ?_
  exact feesBound _ hq _ _ _ _ fun p t a D k hD hp =>
    roundedMenuFeeBound bound s w.x p t a D k (by omega) hD hp

#print axioms roundedMenuBound_of_small
#print axioms priceBound28
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
