import Uniform2754ChainRadiusProofJointNeck22
import Uniform2754ChainRadiusProofJointPilot22
namespace WarmMini.Neck22
set_option maxHeartbeats 30000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 250000

def rollSum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => rollSum f n + f n
def twist (x y : Nat → Nat) (n : Nat) :=
  y n * x 0 + rollSum (fun i => y i * x (n-i)) n
def braid (B : Nat) : List (Fin 4) → Nat → Nat
 | [] => fun n => if n = 0 then 1 else 0
 | i::l => twist (braid B l) (pay B i.val)
def cost (B : Nat) (l : List (Fin 4)) := twist (braid B l) (WarmMini.Pilot22.pay B)
def positions (k : Fin 8) : List (Fin 4) :=
  ([1,2,3] : List (Fin 4)).filter (fun i => k.val.testBit (i.val-1))
def scale (k : Fin 8) := [1000000,114183,248924,6817,939150,18500,47732,1555][k.val]?.getD 0
def law (n : Nat) :=
  ∀ k : Fin 8, cost 1 (positions k) n < 2^(64*n+32) ∧
    ∀ j : Fin 9, j.val ≤ n →
      (cost (2^(64*n+32)) (positions k) n / (2^(64*n+32))^j.val % (2^(64*n+32))) * 1000000 ≤
        (WarmMini.Pilot22.expected n / (2^(64*n+32))^j.val % (2^(64*n+32))) * scale k
theorem c0 : law 0 := by unfold law;decide +kernel
theorem c1 : law 1 := by unfold law;decide +kernel
theorem c2 : law 2 := by unfold law;decide +kernel
theorem c3 : law 3 := by unfold law;decide +kernel
theorem c4 : law 4 := by unfold law;decide +kernel
theorem c5 : law 5 := by unfold law;decide +kernel
theorem c6 : law 6 := by unfold law;decide +kernel
theorem c7 : law 7 := by unfold law;decide +kernel
theorem c8 : law 8 := by unfold law;decide +kernel
#print axioms c8
end WarmMini.Neck22
