import Uniform2754ChainRadiusProofJointSums22
namespace RadiusMini.Trial
open WarmMini
set_option maxHeartbeats 36000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 320000

def frontSum (D y z : Nat) :=
  add (D-y) fun r =>
    first (y+r) (z+r) * (mulDown (z+r) r / mulDown r r) *
    mulDown (D-y) r * (2^42)^(D-y-r)

def folded (m : Fin 16) (p D j a : Nat) :=
  add D fun y => add y fun z =>
    let e := D-y+a
    let k := j-z
    if z ≤ j ∧ k ≤ e then
      frontSum D y z * (via e fun w => via k (back m p w a)) * (2^42)^(44-(D+e))
    else 0

def rowG (p D : Nat) (m : Fin 16) :=
  add 6 fun a => add (D+a) fun j =>
    folded m p D j a * (mulDown D D * mulDown 6 a) * mixF m p D a j

def totalG (p D : Nat) :=
  ((List.finRange 16).map (rowG p D)).sum

def okG (p D : Nat) :=
  totalG p D * 2^320 ≤ RadiusMini.R22Grid.weight (29*D+p) *
    (2^500*(2^42)^44*den*2048^88)
end RadiusMini.Trial
