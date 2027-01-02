import Uniform2754PairedHighMass
namespace Alias29.PairLite.Tape.P2Kernel.Tile
def checkPair (u b q D : Nat) (B C : Rates) (A : Arrivals) (k : Nat) :=
  (List.range 9).all fun x => [1,2].all fun f =>
    (List.range (if b ≤ 1 then 1 else 9)).all fun y =>
      (List.range (if b ≤ 2 then 1 else 9)).all fun z =>
        decide (cell u b q D B A k x f y z ≤ C false f k x y z)
abbrev QK2 (u b q D : Nat) (B C : Rates) (A : Arrivals) (k n : Nat) : Prop :=
  Mass.checkFast u b B A k 1 D n = true ∧ Mass.checkFast u b B A k 2 D n = true ∧
  checkPair u b q D B C A k = true
theorem qk2_of (u b q D : Nat) (B C : Rates) (A : Arrivals) (k n : Nat)
    (h1 : Mass.checkFast u b B A k 1 D n = true := by decide +kernel)
    (h2 : Mass.checkFast u b B A k 2 D n = true := by decide +kernel)
    (hp : checkPair u b q D B C A k = true := by decide +kernel) :
    QK2 u b q D B C A k n := ⟨h1, h2, hp⟩
end Alias29.PairLite.Tape.P2Kernel.Tile
