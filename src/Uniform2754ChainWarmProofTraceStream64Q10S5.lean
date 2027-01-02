import Uniform2754ChainWarmProofTraceStream64Q10S4
namespace WarmCore.Intake.Light.Stream.Stream64Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 10 1 39830474496120479485986522 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def d6 := nextLoss s 5 w5 r5 d5

theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0,1,2] ++ ([3,4,5] ++ ([6,7,8] ++ ([9,10])))) by decide +kernel]
  iterate 3 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem h6 : Saved s 6 w6 d6 := advance h5 (by decide) rows5
#print axioms h6
