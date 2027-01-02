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

theorem check0L0 : List.all [0,1,2] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L1 : List.all [3,4,5] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L2 : List.all [6,7,8] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L3 : List.all [9,10] (part s 0 w0 cached0) = true := by decide +kernel
theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0,1,2] ++ [3,4,5] ++ [6,7,8] ++ [9,10]) by decide +kernel]
  simp only [List.all_append,check0L0,check0L1,check0L2,check0L3,Bool.and_self]
theorem h1 : Saved s 1 w1 d1 := advance h0 (by decide) rows0
#print axioms h1
