import Uniform2754ChainWarmProofTraceStream64Q8S3
namespace WarmCore.Intake.Light.Stream.Stream64Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 64 8 1 54588455008855657453175985 4)
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def d5 := nextLoss s 4 w4 r4 d4

theorem safe4 : limits s 4 w4 = true := by decide +kernel
theorem rows4 : (List.range 10).all (scan s.q (s.rank 4 w4) cached4) = true := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := extend h4 safe4 rows4
#print axioms h5
