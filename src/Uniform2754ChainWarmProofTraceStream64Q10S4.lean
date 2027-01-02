import Uniform2754ChainWarmProofTraceStream64Q10S3
namespace WarmCore.Intake.Light.Stream.Stream64Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 10 1 39830474496120479485986522 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def d5 := nextLoss s 4 w4 r4 d4

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have bound : k < 11 := List.mem_range.mp hk
  clear hk
  interval_cases k <;> decide +kernel
theorem h5 : Saved s 5 w5 d5 := advance h4 (by decide) rows4
#print axioms h5
