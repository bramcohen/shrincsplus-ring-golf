import Uniform2754PairedHighTileKernel
namespace Alias29.PairLite.Tape.P2Kernel.Tile
def column (u b q D : Nat) (B C : Rates) (A : Arrivals) (k x : Nat) :=
  (List.range 3).all fun f =>
    (List.range (if b ≤ 1 then 1 else 9)).all fun y =>
      (List.range (if b ≤ 2 then 1 else 9)).all fun z =>
        decide (cell u b q D B A k x f y z ≤ C false f k x y z)
def piece (u b q D : Nat) (B C : Rates) (A : Arrivals) (k start : Nat) :=
  (List.range 3).all fun j => column u b q D B C A k (start+j)
theorem joinPieces {u b q D : Nat} {B C : Rates} {A : Arrivals} {k : Nat}
    (p : piece u b q D B C A k 0 = true)
    (q1 : piece u b q D B C A k 3 = true)
    (r : piece u b q D B C A k 6 = true) :
    checkLocal u b q D B C A k = true := by
  apply List.all_eq_true.mpr
  intro x hx
  rw [List.mem_range] at hx
  change column u b q D B C A k x = true
  by_cases first : x < 3
  · have v := List.all_eq_true.mp p x (List.mem_range.mpr first)
    rw [Nat.zero_add] at v
    exact v
  by_cases second : x < 6
  · have v := List.all_eq_true.mp q1 (x-3) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le (by omega : 3 ≤ x)] at v
    exact v
  have v := List.all_eq_true.mp r (x-6) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le (by omega : 6 ≤ x)] at v
  exact v
#print axioms joinPieces
end Alias29.PairLite.Tape.P2Kernel.Tile
