import Uniform2754ChainWarmProofForward
import Uniform2754BlockFoldGeneric
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
open _root_.Uniform2754.BlockFold
set_option autoImplicit false

def warmBlock (u k q : ℕ) (A : PairCharges) (K : PolicyRow) (p : ℕ) : Kernel Row ℚ :=
  fun V r => push u k q A K p (fun g => g r) V

theorem warm_dual (u k q : ℕ) (A : PairCharges) (K : PolicyRow)
    (p : ℕ) (f : SumAt Row) (V : Row → ℚ) :
    push u k q A K p f V = f (warmBlock u k q A K p V) := by
  unfold push rank arrive
  apply congrArg f
  funext r
  cases r <;> rfl

theorem warm_append {S B : Type} (K : B → Kernel S ℚ) (xs ys : List B) (V : S → ℚ) :
    foldVal K (xs ++ ys) V = foldVal K ys (foldVal K xs V) := by
  induction xs generalizing V with
  | nil => rfl
  | cons b bs ih => exact ih (K b V)

theorem warm_product (u k q : ℕ) (A : PairCharges) (K : PolicyRow)
    (p : ℕ) (f : SumAt Row) (V : Row → ℚ) :
    traverse u k q A K p f V =
      f (foldVal (warmBlock u k q A K) (List.range p) V) := by
  induction p generalizing f with
  | zero => rfl
  | succ p ih =>
    rw [traverse, ih, warm_dual, List.range_succ, warm_append]
    rfl

def warmInvoice (unit : ℕ) (i : Fin 28) (K : Local) :=
  (∑ a : Fin 3, Load.commonPrice a i *
    (∑ j : Fin 4, Load.unitCap a *
      (let u := Event.width a
       let A := lanes shelf unit u
       let D := finalLane HistU16B8N1.catalogue unit
       let n := i.val+1
       seed u n (K a j) (foldVal (warmBlock u 26 n A (K a j)) (List.range 7)
         (eval u 26 n j A D sharedRaw.expand (K a j) 0))))) * 10^6

theorem warm_invoice (unit : ℕ) (i : Fin 28) (hi : 3 ≤ i.val+1) (K : Local) :
    localCharge unit i K = warmInvoice unit i K := by
  rw [invoiceExact unit i hi K]
  simp only [invoice, warmInvoice, warm_product]

#print axioms warm_dual
#print axioms warm_append
#print axioms warm_product
#print axioms warm_invoice

end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
