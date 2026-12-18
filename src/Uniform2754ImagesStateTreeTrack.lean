import Uniform2754ImagesStatePairTrack
import Uniform2754ImagesStateTreePrice
namespace Uniform2754.Calls.Wire.Opening
open _root_.Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
set_option exponentiation.threshold 600
variable (w : Width) (p : Place) (x : Bases) (h : Table)
theorem treeTracked (xs : RowsSpec) (j : ℕ) :
    traced (treeMachine w p x h xs j) (directList w p x h xs j) (capAt w xs)
      (treeSpend w p x h xs j) (demands w p x h xs j) := by
  induction xs generalizing j with
  | nil => exact tracedFull (ownerPaid h w (widen p) _ _) (by simp [directList,labels,capAt])
  | cons z xs ih =>
    obtain ⟨b,n⟩ := z
    have hl := listCap w p x h xs (2*j)
    have hu := listCap w p x h xs (2*j+1)
    let c := Channel.merge (Fin.ofNat 5 xs.length) (Fin.ofNat 32 j)
    have q := pairTracked (eqr (rsd b)) (fun y => merkleNodeOf (readUpper p h c y))
      (capAt w xs) n 1 (ih (2*j)) (ih (2*j+1)) hl hu
    simp only [one_mul] at q
    have d : demands w p x h ((b,n)::xs) j = (fun i =>
        let k := drawsNeeded b i (directList w p x h xs (2*j)) (directList w p x h xs (2*j+1))
        k + demands w p x h xs (2*j) ((k+1)/2) + demands w p x h xs (2*j+1) (k/2)) := by
      funext i;rw [demands]
    rw [directList,combine,d]
    simp only [drawsNeeded,capAt]
    exact q
#print axioms treeTracked
end
end Uniform2754.Calls.Wire.Opening
