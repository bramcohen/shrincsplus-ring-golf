import Uniform2754ImagesMergeKeys
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 6200
set_option exponentiation.threshold 600
variable (h : Table) (w : Width) (p : Place) (x : Bases)

def loadTree : RowsSpec → ℕ → ℕ → List Packet
  | [],j,t =>
    let o := Fin.ofNat 64 j
    readOwner h w (widen p) o (x o) t
  | (b,n)::xs,j,t =>
    let k := drawsNeeded b t (directList w p x h xs (2*j)) (directList w p x h xs (2*j+1))
    loadTree xs (2*j) ((k+1)/2) ++ loadTree xs (2*j+1) (k/2) ++ keysFor h w p x ((b,n)::xs) j t

theorem paidTree (xs : RowsSpec) (j t : ℕ) :
    (loadTree h w p x xs j t).length ≤ demands w p x h xs j t + t := by
  induction xs generalizing j t with
  | nil =>
    rw [loadTree,readOwnerLength,demands]
    exact Nat.add_le_add_left (min_le_left _ _) _
  | cons z xs ih =>
    obtain ⟨b,n⟩ := z
    let k := drawsNeeded b t (directList w p x h xs (2*j)) (directList w p x h xs (2*j+1))
    have l := ih (2*j) ((k+1)/2)
    have r := ih (2*j+1) (k/2)
    have a := keyCount h w p x ((b,n)::xs) j t
    simp only [loadTree,List.length_append,demands]
    unfold k at l r
    omega
#print axioms paidTree
end
end Uniform2754.Calls.Wire.Opening
