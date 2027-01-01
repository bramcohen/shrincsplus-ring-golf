import Uniform2752Total1DPacked

namespace ShrincsGolfCandidate.Match.Num
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

def witness422Coefficient : Bool :=
  let K : Nat := 2 ^ 24000
  let L := psi1DU 422 20994 3432
  let v := powK K (2 * 422) 7 (packL K L % K ^ (2 * 422 + 1))
  let P := v / K ^ (2 * 422) % K
  let fn := Nat.factorial 422
  Nat.ble (P * (fn * fn) * D ^ (2 * 422 + 1095) * 2 ^ (35 + 10))
    (1023 * S ^ 2 ^ 7 * (2 ^ 7 * 20994) ^ (2 * 422) * 3432 ^ 1095)

theorem witness422Coefficient_ok : witness422Coefficient = true := by
  decide +kernel
#print axioms witness422Coefficient_ok

end ShrincsGolfCandidate.Match.Num
