import Uniform2754IncompleteSideNumbers

namespace Uniform2754.SideEval

def pair (m L h c p scale y : Nat) :=
  side m L h c p (L-1) y scale * side m L h c p L (2048-y-L) scale

def block (m L h c p scale first : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => block m L h c p scale first n + pair m L h c p scale (first+n)

theorem join (m L h c p scale first n k : Nat) :
    block m L h c p scale first (n+k) =
      block m L h c p scale first n + block m L h c p scale (first+n) k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [Nat.add_succ,block,ih]
    simp only [block,Nat.add_assoc]

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem centerBlock : block 0 5 7 6 1 (2^256) 1021 1 =
    3250966702907905245645158684234513707093852081649218914925589145332888643586925144792951541236265847407906059567862603144377 := by
  decide +kernel

#print axioms centerBlock
#print axioms join
end Uniform2754.SideEval
