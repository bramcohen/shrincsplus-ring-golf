import Uniform2754ChainWarmProofTraceStream32Q8S2
namespace WarmCore.Intake.Light.Stream.Stream32Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 32 8 1 1615684199649570727743729 3)
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def d4 := nextLoss s 3 w3 r3 d3

theorem safe3 : limits s 3 w3 = true := by decide +kernel
theorem rows3 : (List.range 10).all (scan s.q (s.rank 3 w3) cached3) = true := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := extend h3 safe3 rows3
#print axioms h4
