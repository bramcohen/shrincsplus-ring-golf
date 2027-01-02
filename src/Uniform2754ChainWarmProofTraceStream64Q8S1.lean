import Uniform2754ChainWarmProofTraceStream64Q8S0
namespace WarmCore.Intake.Light.Stream.Stream64Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 64 8 1 54588455008855657453175985 1)
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def d2 := nextLoss s 1 w1 r1 d1

theorem safe1 : limits s 1 w1 = true := by decide +kernel
theorem rows1 : (List.range 10).all (scan s.q (s.rank 1 w1) cached1) = true := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := extend h1 safe1 rows1
#print axioms h2
