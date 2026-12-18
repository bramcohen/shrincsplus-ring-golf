import Uniform2754ChainRadiusProofJointMixedBatch22
namespace RadiusMini.Many
open WarmMini RadiusMini.Trial RadiusMini.Card RadiusMini.Extended
set_option maxRecDepth 44000
set_option maxHeartbeats 300000000
set_option exponentiation.threshold 1500000

def row (B R live D : Nat) (m : Fin 16) :=
  add R fun a => mulDown R a * jet B live D a m * (2048*B+8)^(R-a)

def root (B b s p D y : Nat) :=
  ((List.finRange 16).map fun m => row B (22-s-b) (s+p) D m * Mixed.strip s p y B m).sum

def together (B b s p D y γ : Nat) :=
  root B b s p D y * (2048*B+8)^γ * (2048*B+1)^(b-p-D-γ)

def weight (b s p D y γ : Nat) :=
  (together base b s p D y γ / base^(22-(s+p)) % base) * (2048^(3*22) * mulDown D D)

def verified (b s p D y γ w : Nat) :=
  together 1 b s p D y γ < base ∧
    weight b s p D y γ * 2^320 ≤ w * (2^500*(2^42)^44*den*2048^88)

def tariff (b s p D y γ : Nat) :=
  let unit := 2^500*(2^42)^44*den*2048^88
  (weight b s p D y γ * 2^320 + unit - 1) / unit

elab "manyPrice22 " b:num s:num p:num D:num y:num γ:num : term => do
  return Lean.mkNatLit (tariff b.getNat s.getNat p.getNat D.getNat y.getNat γ.getNat)

def sampleSmall := manyPrice22 4 2 1 2 1 1
theorem small_ok : verified 4 2 1 2 1 1 sampleSmall := by unfold verified;decide +kernel
def sampleLarge := manyPrice22 16 2 1 8 1 3
theorem large_ok : verified 16 2 1 8 1 3 sampleLarge := by unfold verified;decide +kernel
#eval sampleSmall
#eval sampleLarge
#print axioms small_ok
#print axioms large_ok
end RadiusMini.Many
