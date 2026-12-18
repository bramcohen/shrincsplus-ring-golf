import Uniform2754ChainBinsLookup
import Uniform2754ChainBinsShape
import Uniform2754SmallDense
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainMask Uniform2754.Small.Packed
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

def checkedSlot (u b code x y z w : ℕ) : Bool :=
  let t := Paths.tuple4 x y z w
  Dense.agrees code (Paths.quickDiff b id x y z w)
    (evaluateList u b .center false t) (evaluateList u b .center true t)
    (evaluateList u b .free false t) (evaluateList u b .free true t)

def slab (j : ℕ) (data : ℕ → ℕ → ℕ) (x y : ℕ) :=
  let b := rowBlock j
  let u := rowWidth j
  let L := Paths.cap b + 2
  (List.range L).all fun z => (List.range L).all fun w =>
    checkedSlot u b (Dense.slot (data x y) (z*L+w)) x y z w

def checkedPlane (j : ℕ) (data : ℕ → ℕ → ℕ) : Bool :=
  let L := Paths.cap (rowBlock j) + 2
  (List.range L).all fun x => (List.range L).all fun y => slab j data x y

theorem agreePlane {j : ℕ} {data : ℕ → ℕ → ℕ} (ok : checkedPlane j data = true)
    (x y z w : ℕ) (hx : x < Paths.cap (rowBlock j)+2) (hy : y < Paths.cap (rowBlock j)+2)
    (hz : z < Paths.cap (rowBlock j)+2) (hw : w < Paths.cap (rowBlock j)+2) :
    Dense.agrees (Dense.slot (data x y) (z*(Paths.cap (rowBlock j)+2)+w))
      (Uniform2754.ChainMask.weight (Paths.cap (rowBlock j)) (Paths.vec (rowBlock j)) id (Paths.tuple4 x y z w))
      (component (rowWidth j) (rowBlock j) .center false (Paths.tuple4 x y z w))
      (component (rowWidth j) (rowBlock j) .center true (Paths.tuple4 x y z w))
      (component (rowWidth j) (rowBlock j) .free false (Paths.tuple4 x y z w))
      (component (rowWidth j) (rowBlock j) .free true (Paths.tuple4 x y z w)) = true := by
  have ht (i : Fin 4) : Paths.tuple4 x y z w i ≤ Paths.cap (rowBlock j)+1 := by
    fin_cases i
    · exact Nat.le_of_lt_succ hx
    · exact Nat.le_of_lt_succ hy
    · exact Nat.le_of_lt_succ hz
    · exact Nat.le_of_lt_succ hw
  simp only [checkedPlane,slab,List.all_eq_true,List.mem_range] at ok
  rw [fastWeight,evaluateEq _ _ _ _ _ ht,evaluateEq _ _ _ _ _ ht,
    evaluateEq _ _ _ _ _ ht,evaluateEq _ _ _ _ _ ht]
  exact ok x hx y hy z hz w hw
#print axioms agreePlane
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
