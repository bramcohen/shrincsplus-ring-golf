import Uniform2754ImagesStateBound
import Uniform2754ImagesStateTreePrice
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500
set_option exponentiation.threshold 600

theorem halfBound (h : Table) (p : Position) (i : Fin 128) (x : Base) :
    bounded (halfMachine h p i x) (halfSpend h p i x) 80 := by
  have a := pairBound (fun _ _ : Label => true) (fun y => rebuild h (half p i y.1 y.2))
    5 8 (freeBound (tabulate (buildQuarter h p i x false)))
    (freeBound (tabulate (buildQuarter h p i x true))) (K := 80) le_rfl
  exact a

theorem ownerBound (h : Table) (w : Width) (p : Position) (o : Fin 64) (x : Base × Base) :
    bounded (ownerMachine h w p o x) (ownerSpend h w p o x) (16 * HSize w + 160) :=
  pairBound (fun _ _ => true) (fun y => merkleNodeOf (finish h p o y.1 y.2)) (HSize w) 8
    (halfBound h p (sub o 0) x.1) (halfBound h p (sub o 1) x.2) (by omega)

theorem treeBound (w : Width) (p : Place) (x : Bases) (h : Table) (xs : RowsSpec) (j : ℕ) :
    bounded (treeMachine w p x h xs j) (treeSpend w p x h xs j) (worst w xs) := by
  induction xs generalizing j with
  | nil => exact ownerBound h w (widen p) _ _
  | cons z xs ih =>
    obtain ⟨b,n⟩ := z
    let c := Channel.merge (Fin.ofNat 5 xs.length) (Fin.ofNat 32 j)
    exact pairBound (eqr (rsd b)) (fun y => merkleNodeOf (readUpper p h c y)) (capAt w xs) 1
      (ih (2*j)) (ih (2*j+1)) (by rw [worst];omega)
#print axioms treeBound
end
end Uniform2754.Calls.Wire.Opening
