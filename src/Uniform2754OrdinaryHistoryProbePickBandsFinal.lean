import Uniform2754OrdinaryHistoryProbePickBandsRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def root (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) :=
  Paired.normalized u false (fun _ => run u k d C j 7 0)

theorem collectRoot (u k : ℕ) (d : Fin 4) (C : RowCost H) :
    rawKept u k d C ≤ ∑ j,root u k d C j := by
  unfold rawKept root Paired.normalized Paired.numerator
  refine ratios _ _ _ (by positivity) ?_
  exact collect _ _ _ fun _ => shares _ _ _ (by positivity) (collectRun ..)

def bill (C : Costs) (cut : ℕ) (j : Band) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4,
    Load.unitCap k * root (Event.width k) cut d (C k (i.val+1) d) j

theorem collectBill (C : Costs) (cut : ℕ) :
    tableCost (posted C cut) ≤ ∑ j,tableCost (bill C cut j) := by
  have e : (∑ j,tableCost (bill C cut j)) = tableCost (fun k i => ∑ j,bill C cut j k i) := by
    unfold tableCost
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (mul_sum ..).symm
  rw [e]
  apply tableMono
  intro k i
  unfold posted bill
  by_cases low : i.val+1 ≤ 2
  · simp only [if_pos low,sum_const_zero,le_refl]
  simp only [if_neg low]
  exact collect _ _ _ fun d => shares _ _ _ (Load.capPos k) (collectRoot ..)

theorem separated (choose : Guide) (price : Band → ℚ)
    (receipt : ∀ j,tableCost (bill (netComputed choose) 26 j) ≤ price j/10^6) :
    tableCost actualFour ≤ ((∑ j,price j)+123/1000)/10^6 := by
  apply numerical26 choose
  apply (collectBill _ _).trans
  rw [sum_div]
  exact sum_le_sum fun j _ => receipt j

#print axioms separated
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
