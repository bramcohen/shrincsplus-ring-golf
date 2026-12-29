import RetainFrontFields2752

namespace RetainFrontFields2752
set_option autoImplicit false

def firstList (q d : Nat) (far : Bool) :=
  [1,2,3,4,5,6,7].map (first q d far)

def earlyList (q i : Nat) := (List.range 8).map (early q i)

def fold (q z μ : Nat) (big : Bool) : List (Fin 4) → WarmPacked2752.Rows
  | [] => WarmRaw2752.unit
  | i::is => WarmCook2752.cook (mode q big) (fold q z μ big is) 521
      (earlyList q i.val) (root q z i.val μ)

def slots (v : Nat) (d : Fin 4) :=
  ([0,1,2,3] : List (Fin 4)).filter fun i => v.testBit i.val && decide (d.val < i.val)

def strip (q d : Nat) (big far : Bool) (E : WarmPacked2752.Rows) (r : Nat) :=
  let x := mode q big
  let u := WarmCook2752.cook x E 521 (firstList q d far) r
  if far then fun n s i => 2^32 * WarmRep2752.Inc x anchor u n s i else u

def rows (μ q z : Nat) (d : Fin 4) (k v : Nat) (big : Bool) : WarmPacked2752.Rows :=
  let E := fold q z μ big (slots v d)
  fun n s i =>
    strip q d.val big false E (start q z d.val k μ false) n s i +
    strip q d.val big true E (start q z d.val k μ true) n s i

end RetainFrontFields2752
