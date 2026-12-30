import Uniform2752InteriorBandRootFast

/-! Four exact column scans in threshold order. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandPrice
open Uniform2752InteriorBandValue
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

def highest (z w : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => mx (highest z w i)
      (Nat.mod (Nat.shiftRight z (Nat.mul w i)) (Nat.pow 2 w))

theorem highest_eq (z w n : Nat) : highest z w n =
    (List.range n).foldl (fun m i => max m ((z >>> (w*i)) % 2^w)) 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [highest,mx_eq,List.range_succ,List.foldl_append,ih]
    rfl

def argument (K : Consts) (h r m : Nat) :=
  cdiv (Nat.mul m (Nat.pow (Nat.mul K.alpha K.prices) r)) (Nat.mul h (Nat.pow K.common r))

def scale4 (a b c d : Nat) :=
  raiseRoot (raiseRoot (raiseRoot (rootF d 4) a 1) c 3) b 2

theorem scale4_eq (a b c d : Nat) :
    scale4 a b c d = max (max (max (max 0 (root a 1)) (root b 2)) (root c 3)) (root d 4) := by
  simp only [scale4,raiseRoot_eq,root_eq]
  omega

def tailFee (K : Consts) (y v : List Nat) (h scale : Nat) : List Nat × Nat :=
  let donors := (y.take 2).map (fun u => cdiv (u * K.alpha * K.weight * K.unit ^ 3) h) ++
    (K.shape.zip v).map (fun p => cdiv (p.1 * p.2 * scale) K.prices)
  (donors, cdiv (h * K.cost) (K.weight * K.unit ^ 4))

def fourPrice (K : Consts) (fees a b c d : List Nat → Nat) (y : List Nat) :=
  let v := y.drop 2
  let x := [maxList (v.take 4), maxList ((v.drop 4).take 2), v.getD 6 0, v.getD 7 0]
  let h := cdiv (fees v) 12 + (y.getD 0 0 + y.getD 1 0) * K.weight * K.unit ^ 3
  tailFee K y v h (scale4 (argument K h 1 (a x)) (argument K h 2 (b x))
    (argument K h 3 (c x)) (argument K h 4 (d x)))

def feeFold (fs : List Fee) (v : List Nat) :=
  fs.foldl (fun s f => s + f.2 * prodAt v f.1.1 * (v.getD f.1.2.1 0) ^ f.1.2.2) 0

def columnFold (C : Column) (x : List Nat) :=
  C.pairs.foldl (fun s p => s + p.2 * prodAt x p.1) 0

theorem fromFour (K : Consts) (fs : List Fee) (a b c d : Column) (y : List Nat) :
    fourPrice K (feeFold fs) (unpackMax a) (unpackMax b) (unpackMax c) (unpackMax d) y =
      price K ⟨fs,[a,b,c,d]⟩ y := by
  unfold fourPrice
  dsimp only
  rw [scale4_eq]
  rfl

theorem fromColumn (C : Column) (x : List Nat) :
    highest (columnFold C x) C.shift C.count = unpackMax C x := highest_eq _ _ _

#print axioms fromFour
#print axioms fromColumn
end Uniform2752InteriorBandPrice
