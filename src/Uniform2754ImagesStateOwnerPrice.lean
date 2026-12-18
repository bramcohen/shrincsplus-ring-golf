import Uniform2754ImagesStateZeroPrice
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open Alias29.Shortage (Node merkleNodeOf)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
variable (h : Table) (w : Width) (p : Position)
def halfSpend (i : Fin 128) (x : Base) (z : (halfMachine h p i x).State) := 8*z.1.position

theorem halfPaid (i : Fin 128) (x : Base) :
    priced (halfMachine h p i x) ((List.finRange (HSize w)).map
      (fun k => rebuild h (hSite h w p i x k))) (halfSpend h p i x) halfDemand := by
  have le : HSize w ≤ queue.length := by rw [queue_length];cases w <;> decide
  have e := zeroPrice _ _ (buildQuarter h p i x false) (buildQuarter h p i x true)
    (fun y => rebuild h (half p i y.1 y.2)) (tickets w) le (fun _ => rfl)
    (initCost _ _ (tabulated _)) (initCost _ _ (tabulated _))
  exact e

variable (o : Fin 64) (x : Base × Base)
def ownerSpend (z : (ownerMachine h w p o x).State) :=
  8*z.1.position + halfSpend h p (sub o 0) x.1 z.2.2.1 + halfSpend h p (sub o 1) x.2 z.2.2.2

theorem ownerPaid :
    priced (ownerMachine h w p o x) (labels (actualRoot h w p o x)) (ownerSpend h w p o x)
      (under w) := by
  have e := zeroPrice _ _ _ _ (fun y : Label × Label => merkleNodeOf (finish h p o y.1 y.2))
    (rootTickets w) (rootLength w) (fun _ => rfl)
    (halfPaid h w p (sub o 0) x.1) (halfPaid h w p (sub o 1) x.2)
  simp only [labels,Function.comp_def,actualRoot,sideSite,pick,index,Bool.false_eq_true,if_false,if_true]
  exact e
#print axioms ownerPaid
end
end Uniform2754.Calls.Wire.Opening
