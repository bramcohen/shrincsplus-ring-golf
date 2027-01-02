import Uniform2754ChainWarmProofTraceStreamFast
namespace WarmCore.Intake.Light.Stream.Stream64Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨64,10,1,39830474496120479485986522,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def d0 := s.old 0
theorem h0 : Saved s 0 w0 d0 := beginAt s
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 10 1 39830474496120479485986522 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def d1 := nextLoss s 0 w0 r0 d0

theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have bound : k < 11 := List.mem_range.mp hk
  clear hk
  interval_cases k <;> decide +kernel
theorem h1 : Saved s 1 w1 d1 := advance h0 (by decide) rows0
#print axioms h1
