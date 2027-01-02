import Mathlib.Tactic.Eval
import Uniform2754ChainBinsLookup
import Uniform2754SmallDense
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill

def packedCode (u b x y z w : Nat) :=
  let q := Paths.quickDiff b id x y z w
  if q = 0 then 0 else
    let t := Paths.tuple4 x y z w
    let a := evaluateList u b .center false t
    let v := evaluateList u b .center true t
    let c := evaluateList u b .free false t
    let d := evaluateList u b .free true t
    a + (v <<< 18) + (c <<< 36) + (d <<< 54) +
      ((if q < 0 then 1 else 0) <<< 72) + (q.natAbs <<< 73)

def packedPlane (u b L x y : Nat) : Nat :=
  (List.range (L*L)).foldr (fun j tail =>
    packedCode u b x y (j/L) (j%L) + (tail <<< 96)) 0

def planeRows (u b L t : Nat) : List (List Nat) :=
  (List.range L).map fun x => (List.range L).map fun y =>
    if max x y = L-1 ∨ x+y ≤ t then packedPlane u b L x y else 0
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
