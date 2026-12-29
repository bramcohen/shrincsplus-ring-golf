import RetainRearFields2752
import WarmCook2752

namespace RetainRearFields2752
set_option autoImplicit false

def mode (q : Nat) (big : Bool) : WarmRaw2752.Mode :=
  ⟨if big then max 104 (32+6*(q-1)) else 104,true⟩

def slot (q z w n : Nat) (big : Bool) (d : Fin 4) (E : WarmPacked2752.Rows) :=
  WarmCook2752.cook (mode q big) E 521 (levels q w d.val (depth d.val)) (root q z d.val n)

def fold (q z w n : Nat) (big : Bool) : List (Fin 4) → WarmPacked2752.Rows
  | [] => WarmRaw2752.unit
  | d::ds => slot q z w n big d (fold q z w n big ds)

def count (q h : Nat) : List (Fin 4) → Nat
  | [d] => if 2 ≤ d.val then h else q
  | _ => q

def positions (v : Nat) :=
  ([0,1,2,3] : List (Fin 4)).filter fun d => v.testBit d.val

def rows (q z w h v : Nat) (big : Bool) :=
  fold q z w (count q h (positions v)) big (positions v)

end RetainRearFields2752
