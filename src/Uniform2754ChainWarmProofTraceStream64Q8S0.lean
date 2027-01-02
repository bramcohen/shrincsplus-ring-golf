import Uniform2754ChainWarmProofTraceStreamProposal
namespace WarmCore.Intake.Light.Stream.Stream64Q8
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨64,8,1,54588455008855657453175985,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def d0 := s.old 0
theorem h0 : Saved s 0 w0 d0 := beginAt s
def cached0 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 64 8 1 54588455008855657453175985 0)
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def d1 := nextLoss s 0 w0 r0 d0

theorem safe0 : limits s 0 w0 = true := by decide +kernel
theorem rows0 : (List.range 10).all (scan s.q (s.rank 0 w0) cached0) = true := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := extend h0 safe0 rows0
#print axioms h1
