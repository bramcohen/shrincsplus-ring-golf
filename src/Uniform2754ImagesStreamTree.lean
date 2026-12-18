import Uniform2754ImagesStreamStep
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node merkleNodeOf rsd)
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
variable (w : Width) (p : Place) (x : Bases) (a : Table)

inductive Replay : RowsSpec → ℕ → ℕ → List Node → ℕ → Prop
  | leaf (j t : ℕ) :
    Replay [] j t ((labels (actualRoot a w (widen p) (Fin.ofNat 64 j) (x (Fin.ofNat 64 j)))).take t)
      (under w t)
  | fork {xs : RowsSpec} {j b n t k c d : ℕ} {l r : List Node} {pairs : List (Node × Node)}
    (left : Replay xs (2*j) ((k+1)/2) l c)
    (right : Replay xs (2*j+1) (k/2) r d)
    (read : joinRead b n t l r k = (k,pairs)) :
    Replay ((b,n)::xs) j t (pairs.map fun y =>
      merkleNodeOf (readUpper p a (.merge (Fin.ofNat 5 xs.length) (Fin.ofNat 32 j)) y)) (k+c+d)

theorem replayTree (xs : RowsSpec) (j t : ℕ) :
    Replay w p x a xs j t ((directList w p x a xs j).take t) (demands w p x a xs j t) := by
  induction xs generalizing j t with
  | nil => exact .leaf j t
  | cons z xs ih =>
    obtain ⟨b,n⟩ := z
    rw [directList,← List.map_take,demands]
    exact .fork (ih _ _) (ih _ _) (joinStep b n t _ _)
#print axioms replayTree
end
end Uniform2754.Calls.Wire.Opening
