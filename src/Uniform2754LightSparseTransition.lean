import Uniform2754LightSparseCost

/-! UNTESTED. Test saturation once per age and avoid constructing
the four prices of a saturated row. -/
namespace Uniform2754.LightCost

def sparseCost (D R q k x n : Nat) (M : Nat → Nat)
    (W : Nat → Nat → Nat → Nat → Nat → Nat) (F : Nat → Nat → Nat → Nat) :=
  if k+x+n ≤ q then
    D^(q-n) * R^(q-(k+n)) * sumTo (fun s =>
      let last := decide (s = k+n)
      sumTo (fun hb => hitCost last (sparseBill q n M W s hb) (F hb s)) 2) (k+n+1)
  else 0

theorem sparseCost_eq (D R q k x n : Nat) (M : Nat → Nat)
    (W : Nat → Nat → Nat → Nat → Nat → Nat) (F : Nat → Nat → Nat → Nat) :
    sparseCost D R q k x n M W F = costN D R q k x n M W F := by
  simp only [sparseCost, hitCost_eq, decide_eq_true_eq, sparseBill_eq, costN]

#print axioms sparseCost_eq
end Uniform2754.LightCost
