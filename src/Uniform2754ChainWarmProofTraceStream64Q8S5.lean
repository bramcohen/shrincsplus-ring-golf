import Uniform2754ChainWarmProofTraceStream64Q8S4
namespace WarmCore.Intake.Light.Stream.Stream64Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 64 8 1 54588455008855657453175985 5)
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def d6 := nextLoss s 5 w5 r5 d5

theorem safe5 : limits s 5 w5 = true := by decide +kernel
theorem rows5 : (List.range 10).all (scan s.q (s.rank 5 w5) cached5) = true := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := extend h5 safe5 rows5
#print axioms h6
