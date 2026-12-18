import Uniform2754ChainRadiusProofJointShiftLightFourLive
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

abbrev GroupPrice := ℕ → ℕ → ℕ → ℕ → ℕ

def groupQuote (r q : ℕ) (d : Fin 4) (b lim : ℕ) (m v : Mask) (D j a : ℕ) :=
  if r=0 then integerGroup q d b lim m v D j a else integerGroupG r q d b lim m v D j a

def menuRow (q : ℕ) (G : GroupPrice) (z : Cell) (g D k : ℕ) :=
  sumTo (fun a => sumTo (fun j =>
    let x := G g D j a
    if x=0 then 0 else
      x * (D.factorial * z.ctx.extra.descFactorial a) *
        sleepy (bare z.ctx.active) (tailSleep z D k a) (z.ctx.recent-k-a) j *
        2048^(4*q-(D+a+tailSleep z D k a))) (q+1)) (z.ctx.extra+1)

def MenuBound (q r b : ℕ) (d : Fin 4) (m : Mask) (G : GroupPrice) :=
  ∀ v lim D j a, lim + r + 2 ≤ q → 2 ≤ D → D ≤ b → D+a ≤ q → j ≤ q →
    groupQuote r q d b lim m v D j a ≤ G v.card D j a

theorem menuRowLe {q r b : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (bound : MenuBound q r b d m G) (z : Cell) (v : Mask) (D k : ℕ)
    (small : z.limit+r+2 ≤ q) (low : 2 ≤ D) (budget : D≤b) (ex : D+z.ctx.extra ≤ q) :
    (if r=0 then directRow z q d b m v D k else directRowG r z q d b m v D k)
      ≤ menuRow q G z v.card D k := by
  simp only [directRow,directRowG,dotDigit,dotDigitG,menuRow,sumTo_eq]
  by_cases hr : r=0 <;> simp only [hr,if_true,if_false] <;>
    refine sum_le_sum fun a ha => sum_le_sum fun j hj => ?_
  all_goals
    rw [mem_range] at ha hj
    have h := bound v _ _ j a small low budget (by omega) (by omega)
    simp only [groupQuote,hr,if_true,if_false] at h
    split
    · next e => rw [e] at h; simp [Nat.eq_zero_of_le_zero h]
    iterate 3 apply Nat.mul_le_mul_right
    exact h

def menuTable (q r b s A : ℕ) (G : GroupPrice) (p t : ℕ) (a : Bool) (D k : ℕ) :=
  ∑ v : Mask, sumTo (fun j =>
    multiply (cubeRank s v p (if a then t else t-1) j) (fun _ =>
      menuRow q G (neutral q 0 s r b A p t j) v.card D k)) (q+1)

def menuFee (q r b s A : ℕ) (G : GroupPrice) : OwnerFee :=
  fun p t a D k => topDiv (menuTable q r b s A G p t a D k) gridUnit (LatePair.Joint.common (2^500) q)

theorem menuFeeBound {q r b : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (bound : MenuBound q r b d m G) (s A p t : ℕ) (a : Bool) (D k : ℕ)
    (hs : s+r+b ≤ q) (low : 2≤D) (budget : D+p ≤ b) (hq : q≤7) :
    quoteFees gridUnit q d m r b s A p t a D k ≤ menuFee q r b s A G p t a D k := by
  rw [quoteFeesEq]
  unfold cubeFees menuFee
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  simp only [cubeTable,menuTable,sumTo_eq,multiplyEq]
  refine sum_le_sum fun v _ => sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
  have cap (z : ℕ) : (if q-(q-s-p) ≤ 5 then q-(q-s-p) else z)+r+2 ≤ q := by
    rw [if_pos (show q-(q-s-p) ≤ 5 by omega)];omega
  exact menuRowLe bound (neutral q d s r b A p t j) v D k (cap _) low (by omega)
    (by change D+(q-s-p-(b-p)) ≤ q; omega)

def menuPrice (q r b s A : ℕ) (G : GroupPrice) :=
  highFees b A (menuFee q r b s A G)

theorem menuPriceBound {q r : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (w : Window) (bound : MenuBound q r (q-w.k) d m G)
    (front : emptyFront r q d (q-w.k) m 1)
    (s : ℕ) (ok : s+r ≤ w.k) (hw : w.k≤q) (hq : q≤7) :
    cached gridUnit q d w s m r ≤ menuPrice q r (q-w.k) s w.x G := by
  refine (quoted _ _ _ _ _ _ _ _ front).trans ?_
  exact highFeesBound _ (by omega) _ _ _ _ fun p t a D k hD hp =>
    menuFeeBound bound s w.x p t a D k (by omega) hD hp hq

#print axioms menuPriceBound
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

