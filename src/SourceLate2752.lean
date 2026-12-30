import RetainTransition2752

/-! SourceLean2752.md, Width independence of the late transitions. -/
namespace RetainPacked2752.Late
open Alias29
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 65536
variable (u b : Nat) (hb : 5 ≤ b)
include hb

theorem rates : num u b = num 16 b ∧ den u b = den 16 b := by
  constructor <;> simp only [num, den, if_neg (show b ≠ 0 by omega), if_neg (show ¬ b ≤ 2 by omega),
    if_neg (show b ≠ 3 by omega), if_neg (show b ≠ 4 by omega)]

theorem block_eq (w : State) (q E L : Nat) :
    blockMass w u b q E L = blockMass w 16 b q E L := by
  simp only [blockMass, (rates u b hb).1, (rates u b hb).2]

theorem incoming_eq (q : Nat) (w : State) : incoming u b q w = incoming 16 b q w := by
  funext r
  simp only [incoming, block_eq u b hb]

theorem free_eq : PairLite.freeAt u b = PairLite.freeAt 16 b := by
  funext k n v R m
  simp only [PairLite.freeAt, PairLite.calcTerm, PairLite.starts,
    if_neg (show b ≠ 0 by omega), if_neg (show b ≠ 1 by omega)]

theorem component_eq : component true u b = component true 16 b := by
  funext e l i j a c r out tag
  simp [component, free_eq u b hb]

theorem matrix_eq : matrix true u b = matrix true 16 b := by
  funext e l i j h t
  simp only [matrix, component_eq u b hb]

theorem narrow_eq : narrow u b = narrow 16 b := by
  funext k e l i j h t
  simp only [narrow, kind, if_neg (show b ≠ 0 by omega), if_neg (show b ≠ 1 by omega)]

theorem bill_eq (C : Nat) : bill C u b = bill C 16 b := by
  funext q k i j M n h t
  simp only [bill, matrix_eq u b hb, narrow_eq u b hb]

theorem cost_eq (C : Nat) : cost C u b = cost C 16 b := by
  funext q w i j M F n
  simp only [cost, bill_eq u b hb, (rates u b hb).2]

theorem ordinary_eq : ordinaryPrice u b = ordinaryPrice 16 b := by
  funext q F x
  simp only [ordinaryPrice, cost_eq u b hb, incoming_eq u b hb]

theorem fresh_eq : freshPrice u b = freshPrice 16 b := by
  funext q F x
  simp only [freshPrice, cost_eq u b hb]

#print axioms rates
#print axioms block_eq
#print axioms incoming_eq
#print axioms free_eq
#print axioms component_eq
#print axioms matrix_eq
#print axioms narrow_eq
#print axioms bill_eq
#print axioms cost_eq
#print axioms ordinary_eq
#print axioms fresh_eq
end RetainPacked2752.Late
