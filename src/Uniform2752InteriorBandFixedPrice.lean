import Uniform2752InteriorBandPriceFour

/-! Fixed lengths for the price calculation. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandPrice
set_option autoImplicit false
set_option maxRecDepth 10000

def rounded (n d : Nat) := Nat.div (Nat.sub (Nat.add n d) 1) d

def fixedPrice (K : Consts) (fees a b c d : List Nat → Nat) (y : List Nat) :=
  match y, K.shape with
  | [p,q,r,s,t,u,v,w,x,z],[r',s',t',u',v',w',x',z'] =>
    let vals := [r,s,t,u,v,w,x,z]
    let cols := [mx (mx (mx (mx 0 r) s) t) u,mx (mx 0 v) w,x,z]
    let h := Nat.add (rounded (fees vals) 12)
      (Nat.mul (Nat.mul (Nat.add p q) K.weight) (Nat.pow K.unit 3))
    let scale := scale4 (argument K h 1 (a cols)) (argument K h 2 (b cols))
      (argument K h 3 (c cols)) (argument K h 4 (d cols))
    let first := fun i => rounded (Nat.mul (Nat.mul (Nat.mul i K.alpha) K.weight) (Nat.pow K.unit 3)) h
    let rest := fun i j => rounded (Nat.mul (Nat.mul i j) scale) K.prices
    ([first p,first q,rest r' r,rest s' s,rest t' t,rest u' u,rest v' v,rest w' w,
      rest x' x,rest z' z],rounded (Nat.mul h K.cost) (Nat.mul K.weight (Nat.pow K.unit 4)))
  | _,_ => fourPrice K fees a b c d y

theorem fixedPrice_eq (K : Consts) (fees a b c d : List Nat → Nat) (y : List Nat) :
    fixedPrice K fees a b c d y = fourPrice K fees a b c d y := by
  unfold fixedPrice
  split
  · rename_i h
    simp only [fourPrice,tailFee,h,mx_eq]
    rfl
  · rfl

#print axioms fixedPrice_eq
end Uniform2752InteriorBandPrice
