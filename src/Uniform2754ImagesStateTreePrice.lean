import Uniform2754ImagesStateOwnerPrice
import Uniform2754ImagesStateTree
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases) (h : Table)
def treeSpend : ∀ (xs : RowsSpec) (j : ℕ), (treeMachine w p x h xs j).State → ℕ
  | [],j,z =>
    let o := Fin.ofNat 64 j
    ownerSpend h w (widen p) o (x o) z
  | (b,_)::xs,j,z =>
    let c := Channel.merge (Fin.ofNat 5 xs.length) (Fin.ofNat 32 j)
    pairedCost (eqr (rsd b)) (fun y => merkleNodeOf (readUpper p h c y)) (capAt w xs) 1
      (treeMachine w p x h xs (2*j)) (treeMachine w p x h xs (2*j+1))
      (treeSpend xs (2*j)) (treeSpend xs (2*j+1)) z

theorem treePaid (xs : RowsSpec) (j : ℕ) (e : feedReady w p x h xs j) :
    priced (treeMachine w p x h xs j) (directList w p x h xs j)
      (treeSpend w p x h xs j) (demands w p x h xs j) := by
  induction xs generalizing j with
  | nil => exact ownerPaid h w (widen p) _ _
  | cons z xs ih =>
    obtain ⟨b,n⟩ := z
    rw [feedReady] at e
    obtain ⟨_,l,u⟩ := e
    have hl := readyLength w p x l
    have hu := readyLength w p x u
    let c := Channel.merge (Fin.ofNat 5 xs.length) (Fin.ofNat 32 j)
    have q := paired (eqr (rsd b)) (fun y => merkleNodeOf (readUpper p h c y))
      (capAt w xs) n 1 (ih _ l) (ih _ u) hl hu
    simp only [one_mul] at q
    have d : demands w p x h ((b,n)::xs) j = (fun i =>
        let k := drawsNeeded b i (directList w p x h xs (2*j)) (directList w p x h xs (2*j+1))
        k + demands w p x h xs (2*j) ((k+1)/2) + demands w p x h xs (2*j+1) (k/2)) := by
      funext i;rw [demands]
    rw [directList,combine,d]
    simp only [drawsNeeded,hl,hu]
    exact q
#print axioms treePaid
end
end Uniform2754.Calls.Wire.Opening
