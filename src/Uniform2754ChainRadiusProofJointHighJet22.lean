import Uniform2754ChainRadiusProofJointHighRear22
import Uniform2754ChainRadiusProofJointFrontAll22
import Uniform2754ChainRadiusProofJointMany22
namespace RadiusMini.High
open RadiusMini.Extended RadiusMini.Trial
set_option maxRecDepth 44000
set_option maxHeartbeats 350000000
set_option exponentiation.threshold 1500000

def front (x h : Nat) := limb (2^(64*x+32)) (Propose.firstValue x) h
def finalRow (m : Fin 16) (live x e a j : Nat) :=
  if 12<x ∧ e≤12 then additional m live e a j else rear m live e a j
def reverse (B live x e a : Nat) (m : Fin 16) :=
  add e fun j => finalRow m live x e a j * B^(e-j)
def leftCost (D a x h r : Nat) :=
  let e := D-x+a+r
  front x h * (mulDown h r / mulDown r r) * mulDown (e-a) r * (2^42)^(44-(x+e))
def kernel (B live D a : Nat) (m : Fin 16) :=
  add D fun x => add x fun h => add h fun r =>
    leftCost D a x h r * B^(x-h) * reverse B live x (D-x+a+r) a m
def smart (B live D a : Nat) (m : Fin 16) :=
  if D≤8 then jet B live D a m else kernel B live D a m

def row (B R live D : Nat) (m : Fin 16) :=
  add R fun a => mulDown R a * smart B live D a m * (2048*B+8)^(R-a)
def root (B b s p D y : Nat) :=
  ((List.finRange 16).map fun m => row B (22-s-b) (s+p) D m * Mixed.strip s p y B m).sum

def together (B b s p D y γ : Nat) :=
  root B b s p D y * (2048*B+8)^γ * (2048*B+1)^(b-p-D-γ)
def weight (b s p D y γ : Nat) :=
  (together base b s p D y γ / base^(22-(s+p)) % base) * (2048^(3*22) * mulDown D D)
def verified (b s p D y γ w : Nat) :=
  together 1 b s p D y γ < base ∧
    weight b s p D y γ * 2^320 ≤ w * (2^500*(2^42)^44*den*2048^88)
end RadiusMini.High
