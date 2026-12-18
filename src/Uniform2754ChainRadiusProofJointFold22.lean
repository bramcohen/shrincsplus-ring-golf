import Uniform2754ChainRadiusProofJointCard22x0
import Uniform2754ChainRadiusProofJointCard22x1
import Uniform2754ChainRadiusProofJointCard22x2
import Uniform2754ChainRadiusProofJointCard22x3
namespace RadiusMini.Card
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 300000

def card22 (L R : Nat) (big regular : Bool) (i : Fin 4) (n : Nat) :=
  match i with
  | 0 => WarmMini.Tail.Card22x0.pay L R big regular n
  | 1 => WarmMini.Tail.Card22x1.pay L R big regular n
  | 2 => WarmMini.Tail.Card22x2.pay L R big regular n
  | 3 => WarmMini.Tail.Card22x3.pay L R big regular n

def fold22 (L R : Nat) (big : Bool) : List (Fin 4) → Nat → Nat
  | [],n => if n=0 then 1 else 0
  | i::l,n => card22 L R big false i n * fold22 L R big l 0 +
      ((List.range n).map (fun j => card22 L R big true i j * fold22 L R big l (n-j))).sum


def slots22 (m : Fin 16) := ([0,1,2,3] : List (Fin 4)).filter fun i => m.val.testBit i.val

theorem fit : ∀ m : Fin 16, ∀ big : Bool, ∀ n : Fin 15,
    fold22 14 1 big (slots22 m) n.val < 2^928 := by decide +kernel

#print axioms fit
end RadiusMini.Card
