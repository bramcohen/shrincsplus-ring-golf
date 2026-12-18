import Uniform2754ChainRadiusProofJointBase22
import Uniform2754ChainRadiusProofJointFold22
import Uniform2754ChainRadiusProofJointLate22x2Small
import Uniform2754ChainRadiusProofJointLate22x2Big
import Uniform2754ChainRadiusProofJointLate22x3Small
import Uniform2754ChainRadiusProofJointLate22x3Big
import Uniform2754ChainRadiusProofJointEnvelope22Grid
import Uniform2754ChainWarmProofTracePilot
namespace RadiusMini.Trial
open WarmMini WarmMini.Tail RadiusMini.Card
set_option maxHeartbeats 32000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 320000

def add (n : Nat) (f : Nat → Nat) := ((List.range (n+1)).map f).sum

def mulDown (n : Nat) : Nat → Nat
  | 0 => 1
  | a+1 => (n-a)*mulDown n a

def back (m : Fin 16) (p e a j : Nat) :=
  let big := decide (12 < e)
  if m=4 then
    let w := if big then
        if p ≤ 2 then Late22x2Big.expected10 e else Late22x2Big.expected11 e
      else if p ≤ 2 then Late22x2Small.expected10 e else Late22x2Small.expected11 e
    limb (2^(64*e+32)) w (a*(e+1)+j)
  else if m=8 then
    let w := if big then
        if p ≤ 2 then Late22x3Big.expected10 e else Late22x3Big.expected11 e
      else if p ≤ 2 then Late22x3Small.expected10 e else Late22x3Small.expected11 e
    limb (2^(64*e+32)) w (a*(e+1)+j)
  else limb (2^928) (fold22 14 (2^928) big (slots22 m) e) (a*15+j)

def ticket (m : Fin 16) (p D j a : Nat) :=
  add D fun x => add x fun h => add h fun r =>
    let e := D-x+a+r
    let k := j-(h-r)
    if h-r ≤ j ∧ k ≤ e then
      first x h * (mulDown h r / mulDown r r) *
      back m p e a k * mulDown (e-a) r * (2^42)^(44-(x+e))
    else 0

def sleep (u : Nat) : Nat → Nat → Nat → Nat
  | 0,_,j => fee u j
  | n+1,k,j => via (k-1) fun z =>
    2048*sleep u n z j + (if k=0 then 1 else 8)*via (j+1) (sleep u n z)

def price (p D u a j : Nat) :=
  if 6 ≤ u then if j=0 then den * 2048^(22-u-(D+a)) else 0
  else sleep u (22-u-(D+a)) (14+p-u-a) j

def mix (m : Fin 16) (p D a j : Nat) :=
  add (8+p) fun u => WarmCore.amount (WarmCore.Pilot.val p) (m.val*(8+p+1)+u)
    * price p D u a j * 2048^(66+u)

def row (p D : Nat) (m : Fin 16) :=
  add 6 fun a => add (D+a) fun j =>
    ticket m p D j a * (mulDown D D * mulDown 6 a) * mix m p D a j

def total (p D : Nat) :=
  ((List.finRange 16).map (row p D)).sum

def ok (p D : Nat) :=
  total p D * 2^320 ≤ RadiusMini.R22Grid.weight (29*D+p) *
    (2^500*(2^42)^44*den*2048^88)
end RadiusMini.Trial

