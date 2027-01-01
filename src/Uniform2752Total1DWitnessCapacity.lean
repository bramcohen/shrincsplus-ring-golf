import Uniform2752Total1DPacked

namespace ShrincsGolfCandidate.Match.Num
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

def witness422Capacity : Bool :=
  Nat.blt ((psi1DU 422 20994 3432).sum ^ 2 ^ 7) (2 ^ 24000)

theorem witness422Capacity_ok : witness422Capacity = true := by
  decide +kernel
#print axioms witness422Capacity_ok

end ShrincsGolfCandidate.Match.Num
