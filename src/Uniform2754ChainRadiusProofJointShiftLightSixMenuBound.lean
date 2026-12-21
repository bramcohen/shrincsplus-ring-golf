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

def RoundedMenuFrom (start q r b : ℕ) (d : Fin 4) (m : Mask) (G : GroupPrice) :=
  ∀ (v : Mask) (on D j a : ℕ), on+r+D ≤ q → start ≤ D → D ≤ b → D+a ≤ q → j ≤ q →
    groupQuote r q d b (menuLimit q on) m v D j a ≤ G v.card D j a

def RoundedMenuBound (q r b : ℕ) (d : Fin 4) (m : Mask) (G : GroupPrice) :=
  ∀ (v : Mask) (on D j a : ℕ), on+r+D ≤ q → 2 ≤ D → D ≤ b → D+a ≤ q → j ≤ q →
    groupQuote r q d b (menuLimit q on) m v D j a ≤ G v.card D j a

theorem roundedMenuBound_of_small {q r b : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (bound : MenuBound q r b d m G) (hq : q ≤ 7) : RoundedMenuBound q r b d m G := by
  intro v on D j a cap low budget ex hj
  unfold menuLimit
  rw [if_pos (show on ≤ 5 by omega)]
  exact bound v on D j a (by omega) low budget ex hj

private theorem roundedRowLe {start q r b : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (bound : RoundedMenuFrom start q r b d m G) (z : Cell) (v : Mask) (D k on : ℕ)
    (eq : z.limit = menuLimit q on) (cap : on+r+D ≤ q)
    (low : start ≤ D) (budget : D≤b) (ex : D+z.ctx.extra ≤ q) :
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

theorem roundedMenuFeeFrom {start q r b : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (bound : RoundedMenuFrom start q r b d m G) (s A p t : ℕ) (a : Bool) (D k : ℕ)
    (hs : s+r+b ≤ q) (low : start≤D) (budget : D+p ≤ b) :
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

theorem roundedMenuFeeBound {q r b : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (bound : RoundedMenuBound q r b d m G) (s A p t : ℕ) (a : Bool) (D k : ℕ)
    (hs : s+r+b ≤ q) (low : 2≤D) (budget : D+p ≤ b) :
    quoteFees gridUnit q d m r b s A p t a D k ≤ menuFee q r b s A G p t a D k :=
  roundedMenuFeeFrom (start := 2) (q := q) (r := r) (b := b) (d := d) (m := m) (G := G)
    bound s A p t a D k hs low budget

namespace SmallLane

theorem priceBound28 {q r : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (w : Window) (bound : RoundedMenuBound q r (q-w.k) d m G)
    (front : emptyFront r q d (q-w.k) m 1)
    (s : ℕ) (ok : s+r ≤ w.k) (hw : w.k≤q) (hq : q≤28) :
    cached gridUnit q d w s m r ≤ price q r (q-w.k) s w.x G := by
  refine (quoted _ _ _ _ _ _ _ _ front).trans ?_
  exact feesBound _ hq _ _ _ _ fun p t a D k hD hp =>
    roundedMenuFeeBound bound s w.x p t a D k (by omega) hD hp

open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk

def feesFrom (L b A : ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 26 (b-L)), ∑ t ∈ admissibleAges b A p,
    ∑ D ∈ Ico (L+1) (b-p+1), ∑ k ∈ range (D+1),
      multiply (cold (b-A) (p-t) (D-k)) (fun _ =>
        multiply (hot A t k false) (fun _ => F p t false D k) +
        multiply (hot A t k true) (fun _ => F p t true D k))

theorem feesFromBound (L q : ℕ) (hq : q ≤ 28) (d : Fin 4) (w : Window)
    (G F : OwnerFee)
    (h : ∀ p t a D k, L+1 ≤ D → D+p ≤ q-w.k →
      G p t a D k ≤ F p t a D k) :
    cutLanes q d w (q-w.k) L G ≤ feesFrom L (q-w.k) w.x F := by
  unfold cutLanes feesFrom
  refine sum_le_sum fun p hp => sum_le_sum fun t _ =>
    sum_le_sum fun D hD => sum_le_sum fun k _ => ?_
  rw [mem_range] at hp
  rw [mem_Ico] at hD
  simp only [multiplyEq,← coldEq,← hotEq,← quietEq]
  exact Nat.mul_le_mul (coldBound q hq _ _ _ _) (Nat.add_le_add
    (Nat.mul_le_mul (hotBound q _ _ _ _ _) (h _ _ _ _ _ hD.1 (by omega)))
    (Nat.mul_le_mul (hotBound q _ _ _ _ _) (h _ _ _ _ _ hD.1 (by omega))))

def priceFrom (L q r b s A : ℕ) (G : GroupPrice) :=
  feesFrom L b A (menuFee q r b s A G)

/-- With L = 0, only the zero-fee front is discarded and D = 1
    contributes to the panel like any other positive fee. -/
theorem priceFromBound {L q r : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (w : Window) (bound : RoundedMenuFrom (L+1) q r (q-w.k) d m G)
    (front : emptyFront r q d (q-w.k) m L)
    (s : ℕ) (ok : s+r ≤ w.k) (hw : w.k≤q) (hq : q≤28) :
    cached gridUnit q d w s m r ≤ priceFrom L q r (q-w.k) s w.x G := by
  refine (quoted _ _ _ _ _ _ _ _ front).trans ?_
  exact feesFromBound L _ hq _ _ _ _ fun p t a D k hD hp =>
    roundedMenuFeeFrom bound s w.x p t a D k (by omega) hD hp

def allFees (b A : ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 25 b+1), ∑ t ∈ admissibleAges b A p,
    ∑ D ∈ range (b-p+1), ∑ k ∈ range (D+1),
      multiply (cold (b-A) (p-t) (D-k)) (fun _ =>
        multiply (hot A t k false) (fun _ => F p t false D k) +
        multiply (hot A t k true) (fun _ => F p t true D k))

def allPrice (q r b s A : ℕ) (G : GroupPrice) :=
  allFees b A (menuFee q r b s A G)

/-- No zero-front premise. In particular, at b = 0 the p = D = k = 0
    term survives. Passing through cutLanes would drop this term. -/
theorem allPriceBound {q r : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (w : Window) (bound : RoundedMenuFrom 0 q r (q-w.k) d m G)
    (s : ℕ) (ok : s+r ≤ w.k) (hw : w.k≤q) (hq : q≤28) :
    cached gridUnit q d w s m r ≤ allPrice q r (q-w.k) s w.x G := by
  have pay (p t : ℕ) (a : Bool) (D k : ℕ) (budget : D+p ≤ q-w.k) :
      chosenFees gridUnit q d m r (q-w.k) s w.x p t a D k ≤
        menuFee q r (q-w.k) s w.x G p t a D k := by
    have h := roundedMenuFeeFrom bound s w.x p t a D k (by omega) (Nat.zero_le D) budget
    rw [quoteFeesEq] at h
    exact (cubeFeesBound _ _ _ _ _ _ _ _ _ _ _ _ _).trans h
  unfold cached splitLanes allPrice allFees
  refine sum_le_sum fun p hp => sum_le_sum fun t _ =>
    sum_le_sum fun D hD => sum_le_sum fun k _ => ?_
  rw [mem_range] at hp hD
  have budget : D+p ≤ q-w.k := by omega
  simp only [multiplyEq,← coldEq,← hotEq,← quietEq]
  exact Nat.mul_le_mul (coldBound q hq _ _ _ _) (Nat.add_le_add
    (Nat.mul_le_mul (hotBound q _ _ _ _ _) (pay p t false D k budget))
    (Nat.mul_le_mul (hotBound q _ _ _ _ _) (pay p t true D k budget)))

#print axioms allPriceBound
#print axioms priceFromBound
#print axioms roundedMenuBound_of_small
#print axioms priceBound28
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
