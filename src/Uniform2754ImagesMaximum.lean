import Uniform2754ImagesTotalDemand
namespace Uniform2754.Calls.Wire.Opening
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage (Node)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5500
theorem extensions_bound (n t : ℕ) : extensions n t ≤ n+n := by
  unfold extensions
  rw [show n+n = (List.finRange n).length+(List.finRange n).length by simp,scan_eq]
  exact stop_bound _ _ _ _
theorem draws_bound (b t : ℕ) (l r : List Node) :
    drawsNeeded b t l r ≤ l.length+r.length := by
  rw [drawsNeeded,scan_eq]
  exact stop_bound _ _ _ _
variable (w : Width)
def capAt : RowsSpec → ℕ
  | [] => rootCount w
  | (_,n)::_ => n
def worst : RowsSpec → ℕ
  | [] => 16 * HSize w + 160
  | _::xs => 2 * capAt w xs + 2 * worst xs
theorem prices : 2 * capAt w (levels w) + 2 * worst w (levels w) = cost (search w) := by
  cases w <;> decide +kernel

variable (p : Place) (x : Bases) (a : Table)
theorem listCap (xs : RowsSpec) (j : ℕ) :
    (directList w p x a xs j).length ≤ capAt w xs := by
  cases xs with
  | nil => simp only [directList,labels,List.length_map,List.length_finRange,capAt,le_refl]
  | cons z xs =>
    cases z
    simp only [directList,List.length_map,combine,List.length_take,capAt]
    exact min_le_left _ _

theorem drawCap (xs : RowsSpec) (j b t : ℕ) :
    drawsNeeded b t (directList w p x a xs (2*j)) (directList w p x a xs (2*j+1)) ≤
      2 * capAt w xs := by
  rw [two_mul (capAt w xs)]
  exact (draws_bound ..).trans (Nat.add_le_add (listCap ..) (listCap ..))

theorem underCap (t : ℕ) : under w t ≤ worst w [] := by
  have step (k : ℕ) : halfDemand k ≤ 80 := by
    unfold halfDemand;have := extensions_bound 5 k;omega
  unfold under
  rw [worst]
  have := extensions_bound (HSize w) t
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 this) (step _)) (step _)).trans (by omega)

theorem demandCap (xs : RowsSpec) (j t : ℕ) : demands w p x a xs j t ≤ worst w xs := by
  induction xs generalizing j t with
  | nil => rw [demands];exact underCap w t
  | cons z xs ih =>
    cases z
    rw [demands,worst,two_mul (worst w xs),←Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add (drawCap ..) (ih _ _)) (ih _ _)

theorem rootCap (t : ℕ) : rootDemand w p x a t ≤ cost (search w) := by
  rw [←prices,two_mul (worst w (levels w)),←Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (drawCap w p x a _ 0 _ _) (demandCap ..)) (demandCap ..)
#print axioms rootCap
end
end Uniform2754.Calls.Wire.Opening
