import Uniform2754ChainRadiusProofJointTrial22
namespace RadiusMini.Trial
open WarmMini
set_option maxHeartbeats 36000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 300000
theorem viaEq (n : Nat) (f : Nat → Nat) : via n f = f n := by cases n <;> rfl
def fast (m : Fin 16) (p D j a : Nat) :=
  add D fun x => add x fun h => add h fun r =>
    let e := D-x+a+r
    let k := j-(h-r)
    if h-r ≤ j ∧ k ≤ e then
      first x h * (mulDown h r / mulDown r r) *
      (via e fun z => via k (back m p z a)) * mulDown (e-a) r * (2^42)^(44-(x+e))
    else 0


theorem fastEq : fast = ticket := by funext m p D j a; simp only [fast,ticket,viaEq]
def mixF (m : Fin 16) (p D a j : Nat) :=
  add (8+p) fun u => WarmCore.amount (WarmCore.Pilot.val p) (m.val*(8+p+1)+u)
    * price p D u a j * 2048^(66+u)

def rowF (p D : Nat) (m : Fin 16) :=
  add 6 fun a => add (D+a) fun j =>
    fast m p D j a * (mulDown D D * mulDown 6 a) * mixF m p D a j

def totalF (p D : Nat) :=
  ((List.finRange 16).map (rowF p D)).sum

def okF (p D : Nat) :=
  totalF p D * 2^320 ≤ RadiusMini.R22Grid.weight (29*D+p) *
    (2^500*(2^42)^44*den*2048^88)
theorem eqF (p D : Nat) : ok p D = okF p D := by
  have eq : row p D = rowF p D := by funext m; simp only [row,rowF,mix,mixF,fastEq]
  simp only [ok,okF,total,totalF,eq]
end RadiusMini.Trial


