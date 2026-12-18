import Uniform2754ChainRadiusProofJointCached22
namespace RadiusMini.Trial
open WarmMini
set_option maxHeartbeats 200000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 320000

def baseMix (p : Nat) (m : Fin 16) (j : Nat) :=
  add (8+p) fun u =>
    WarmCore.amount (WarmCore.Pilot.val p) (m.val*(8+p+1)+u) * 2048^u *
      (if u ≥ 6 then if j=0 then den*2048^(8+p-u) else 0
       else sleep u (8+p-u) (8+p-u) j)
def sumJet (p B : Nat) (m : Fin 16) :=
  add (14-p) fun j => baseMix p m j * B^j
def revFront (B D y : Nat) := add y fun z => frontSum D y z * B^(y-z)
def revBack (B p e a : Nat) (m : Fin 16) :=
  add e fun k => backC m p e a k * B^(e-k)
def half (B p D a : Nat) (m : Fin 16) :=
  add D fun y =>
    let e := D-y+a
    revFront B D y * (via e fun i => revBack B p i a m) * (2^42)^(44-(D+e))
def built (B p D : Nat) (m : Fin 16) :=
  (add 6 fun a => mulDown 6 a * half B p D a m * (2048*B+8)^(6-a)) *
    sumJet p B m * (2048*B+1)^(8-p-D)
def base := 2^6400
def batched (p D : Nat) (m : Fin 16) :=
  (built base p D m / base^(14-p) % base) * (2048^(3*22) * mulDown D D)
def invoice (p D : Nat) :=
  (∀ m : Fin 16,built 1 p D m < base) ∧
  ((List.finRange 16).map (batched p D)).sum * 2^320 ≤ RadiusMini.R22Grid.weight (29*D+p) *
    (2^500*(2^42)^44*den*2048^88)

theorem hardest : invoice 0 8 := by unfold invoice; decide +kernel
#print axioms hardest
end RadiusMini.Trial
