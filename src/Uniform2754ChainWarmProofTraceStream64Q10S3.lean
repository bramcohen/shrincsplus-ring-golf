import Uniform2754ChainWarmProofTraceStream64Q10S2
namespace WarmCore.Intake.Light.Stream.Stream64Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 10 1 39830474496120479485986522 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def d4 := nextLoss s 3 w3 r3 d3

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have bound : k < 11 := List.mem_range.mp hk
  clear hk
  interval_cases k <;> decide +kernel
theorem h4 : Saved s 4 w4 d4 := advance h3 (by decide) rows3
#print axioms h4
