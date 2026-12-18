import Uniform2754OrdinaryTree
import Uniform2754OrdinaryHistoryDrawScore
import Uniform2754OrdinaryWhole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch Partial Partial.Flex Partial.Flex.Wide
open Partial.Flex.Wide.History2754 Partial.Flex.Wide.History2754.Witness
open Discount (Selection)
open Repeated (numerical terminalQuote scoreRate rootRate)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

abbrev Guide := ∀ (_ : Fin 3) (n : ℕ),Fin 4 → Paired.Mask →
    (Fin n → Status) → (Fin n → Choice) → (Fin n → Run) → Selection

def computed (choose : Guide) : Costs :=
  fun k n d m g r b =>
    let s := choose k n d m g r b
    max 0 (numerical n (cap n) d r b s
      (terminalQuote n (cap n) (Event.width k) d m g r b s table8 scoreRate rootRate))

theorem computedPrices (choose : Guide) : priced (computed choose) := by
  intro k n low high d
  refine ⟨fun _ _ _ _ => le_max_left ..,?_⟩
  intro c m S M g old r V A prior sv nv mv mid b avail Z N sz nz mz next
  let s := choose k n d m g r b
  have hu := widthOK k
  have hw : ((routeOf k c).site 0).val < Event.width k := c.1.isLt
  have nn (j) : 0 ≤ N j :=
    (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (next j))
  refine ⟨s,?_⟩
  unfold computed
  dsimp only
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (prod_nonneg fun j _ => nn j))
  unfold Discount.requested
  refine Repeated.quoted hu hw old sv nv sz nz mv mz mid next scoreRate rootRate ?_ ?_
    s table8 (fun _ _ _ => le_rfl)
  · intro j prev far score _ R sub marks o hit
    exact Repeated.scoreInput hu hw prev sub marks o hit
  intro j prev R sub marks o hit
  exact Repeated.rootInput hu hw prev sub marks o hit

theorem computeWhole (choose : Guide) :
    smallBill deepRate ≤ tableCost (fourLayers (computed choose)) + tableCost otherLayers :=
  wholeBill _ (computedPrices choose)
#print axioms computeWhole
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
