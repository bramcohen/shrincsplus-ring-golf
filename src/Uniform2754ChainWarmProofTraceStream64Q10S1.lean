import Uniform2754ChainWarmProofTraceStream64Q10S0
namespace WarmCore.Intake.Light.Stream.Stream64Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 10 1 39830474496120479485986522 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def d2 := nextLoss s 1 w1 r1 d1

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1,2] ++ ([3,4,5] ++ ([6,7,8] ++ ([9,10])))) by decide +kernel]
  iterate 3 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 := advance h1 (by decide) rows1
#print axioms h2
