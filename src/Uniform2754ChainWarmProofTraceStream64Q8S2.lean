import Uniform2754ChainWarmProofTraceStream64Q8S1
namespace WarmCore.Intake.Light.Stream.Stream64Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 64 8 1 54588455008855657453175985 2)
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def d3 := nextLoss s 2 w2 r2 d2

theorem safe2 : limits s 2 w2 = true := by decide +kernel
theorem rows2 : (List.range 10).all (scan s.q (s.rank 2 w2) cached2) = true := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := extend h2 safe2 rows2
#print axioms h3
