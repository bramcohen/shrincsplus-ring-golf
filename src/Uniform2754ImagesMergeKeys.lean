import Uniform2754ImagesOwnerRead
import Uniform2754ImagesStreamStep
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Node merkleNodeOf)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500
set_option exponentiation.threshold 600
def upperKey (p : Place) (c : Channel) (y : Pair) : Packet :=
  ⟨upper p c y.1.toFin y.2.toFin,upper_bound ..⟩

def mergedPairs (b n t : ℕ) (l u : List Node) :=
  let k := drawsNeeded b t l u
  (joinRead b n t (l.take ((k+1)/2)) (u.take (k/2)) k).2
theorem mergedCorrect (b n t : ℕ) (l u : List Node) :
    mergedPairs b n t l u = (combine b n l u).take t :=
  congrArg Prod.snd (joinStep b n t l u)

variable (h : Table) (w : Width) (p : Place) (x : Bases)
def keysFor : RowsSpec → ℕ → ℕ → List Packet
  | [],j,t =>
    let o := Fin.ofNat 64 j
    ownerKeys h w (widen p) o (x o) t
  | (b,n)::xs,j,t =>
    let l := directList w p x h xs (2*j)
    let u := directList w p x h xs (2*j+1)
    (mergedPairs b n t l u).map (upperKey p (.merge (Fin.ofNat 5 xs.length) (Fin.ofNat 32 j)))

theorem keyValues (xs : RowsSpec) (j t : ℕ) :
    (keysFor h w p x xs j t).map (merkleNodeOf ∘ h) =
      (directList w p x h xs j).take t := by
  cases xs with
  | nil => exact ownerExact h w (widen p) _ _ _
  | cons z xs =>
    cases z
    rw [keysFor,mergedCorrect,directList,←List.map_take,List.map_map]
    rfl
theorem keyCount (xs : RowsSpec) (j t : ℕ) :
    (keysFor h w p x xs j t).length ≤ t := by
  have e := congrArg List.length (keyValues h w p x xs j t)
  rw [List.length_map,List.length_take] at e
  exact e.le.trans (min_le_left _ _)
#print axioms keyValues
#print axioms keyCount
end
end Uniform2754.Calls.Wire.Opening
