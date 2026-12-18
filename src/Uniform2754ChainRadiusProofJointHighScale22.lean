import Uniform2754ChainRadiusProofJointFrontAll22
import Uniform2754ChainRadiusProofJointNeck22Sum
namespace WarmMini.Neck22
set_option maxHeartbeats 180000000
set_option maxRecDepth 44000
set_option exponentiation.threshold 600000
def scales : List (List Nat) := [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [1000000, 0, 0, 0, 0, 0, 0, 0], [1000000, 14170, 14170, 0, 127527, 0, 0, 0], [1000000, 62096, 80710, 690, 474412, 6205, 6205, 0], [1000000, 62096, 80710, 1203, 474412, 7606, 9746, 80], [1000000, 62096, 142198, 3569, 474412, 12397, 26695, 478], [1000000, 62096, 142198, 3569, 474412, 12397, 26695, 478], [1000000, 114183, 248924, 6817, 939150, 18500, 47732, 1555], [1000000, 114183, 248924, 6817, 939150, 18500, 47732, 1555], [1000000, 268437, 821485, 27877, 2148796, 73598, 195890, 7035], [1000000, 268437, 821485, 27877, 2148796, 73598, 195890, 7035], [1000000, 480924, 2250521, 106970, 3747255, 228048, 727789, 34606], [1000000, 480924, 2250521, 106970, 3747255, 228048, 727789, 34606], [1000000, 1143669, 5524193, 363369, 7954313, 694497, 2464860, 152783], [1000000, 1143669, 5524193, 363369, 7954313, 694497, 2464860, 152783], [1000000, 3993822, 14302422, 1344672, 21109970, 2737986, 9480453, 705263], [1000000, 3993822, 14302422, 1344672, 21109970, 2737986, 9480453, 705263], [1000000, 17410666, 42294302, 6256040, 66391857, 13372033, 45013643, 4035926], [1000000, 17410666, 42294302, 6256040, 66391857, 13372033, 45013643, 4035926], [1000000, 83833354, 141054925, 36073509, 236877173, 76695521, 254860244, 28290697], [1000000, 83833354, 141054925, 36073509, 236877173, 76695521, 254860244, 28290697], [1000000, 407881458, 516543606, 240991034, 894945985, 510782768, 1627369863, 229825961]]
def byDegree (n : Nat) (k : Fin 8) := (scales[n]?.getD [])[k.val]?.getD 0
theorem increase : ∀ a b : Fin 23,a.val ≤ b.val → ∀ k : Fin 8,
    byDegree a.val k ≤ byDegree b.val k := by decide +kernel
def fullLaw (n : Nat) :=
  ∀ k : Fin 8, cost 1 (positions k) n < 2^(64*n+32) ∧
    ∀ j : Fin 23, j.val ≤ n →
      (cost (2^(64*n+32)) (positions k) n / (2^(64*n+32))^j.val % (2^(64*n+32))) * 1000000 ≤
        (RadiusMini.Propose.firstValue n / (2^(64*n+32))^j.val % (2^(64*n+32))) * byDegree n k
theorem full0 : fullLaw 0 := by unfold fullLaw;decide +kernel
theorem full1 : fullLaw 1 := by unfold fullLaw;decide +kernel
theorem full2 : fullLaw 2 := by unfold fullLaw;decide +kernel
theorem full3 : fullLaw 3 := by unfold fullLaw;decide +kernel
theorem full4 : fullLaw 4 := by unfold fullLaw;decide +kernel
theorem full5 : fullLaw 5 := by unfold fullLaw;decide +kernel
theorem full6 : fullLaw 6 := by unfold fullLaw;decide +kernel
theorem full7 : fullLaw 7 := by unfold fullLaw;decide +kernel
theorem full8 : fullLaw 8 := by unfold fullLaw;decide +kernel
theorem full9 : fullLaw 9 := by unfold fullLaw;decide +kernel
theorem full10 : fullLaw 10 := by unfold fullLaw;decide +kernel
theorem full11 : fullLaw 11 := by unfold fullLaw;decide +kernel
theorem full12 : fullLaw 12 := by unfold fullLaw;decide +kernel
theorem full13 : fullLaw 13 := by unfold fullLaw;decide +kernel
theorem full14 : fullLaw 14 := by unfold fullLaw;decide +kernel
theorem full15 : fullLaw 15 := by unfold fullLaw;decide +kernel
theorem full16 : fullLaw 16 := by unfold fullLaw;decide +kernel
theorem full17 : fullLaw 17 := by unfold fullLaw;decide +kernel
theorem full18 : fullLaw 18 := by unfold fullLaw;decide +kernel
theorem full19 : fullLaw 19 := by unfold fullLaw;decide +kernel
theorem full20 : fullLaw 20 := by unfold fullLaw;decide +kernel
theorem full21 : fullLaw 21 := by unfold fullLaw;decide +kernel
theorem full22 : fullLaw 22 := by unfold fullLaw;decide +kernel
theorem allCosts : ∀ n : Fin 23, fullLaw n.val
  | 0 => full0
  | 1 => full1
  | 2 => full2
  | 3 => full3
  | 4 => full4
  | 5 => full5
  | 6 => full6
  | 7 => full7
  | 8 => full8
  | 9 => full9
  | 10 => full10
  | 11 => full11
  | 12 => full12
  | 13 => full13
  | 14 => full14
  | 15 => full15
  | 16 => full16
  | 17 => full17
  | 18 => full18
  | 19 => full19
  | 20 => full20
  | 21 => full21
  | 22 => full22
  | ⟨n+23,h⟩ => by omega
#print axioms allCosts
#print axioms increase
end WarmMini.Neck22
