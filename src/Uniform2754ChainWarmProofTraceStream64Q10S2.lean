import Uniform2754ChainWarmProofTraceStream64Q10S1
namespace WarmCore.Intake.Light.Stream.Stream64Q10
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 10 1 39830474496120479485986522 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def d3 := nextLoss s 2 w2 r2 d2

theorem check2L0 : List.all [0,1,2] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L1 : List.all [3,4,5] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L2 : List.all [6,7,8] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L3 : List.all [9,10] (part s 2 w2 cached2) = true := by decide +kernel
theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1,2] ++ [3,4,5] ++ [6,7,8] ++ [9,10]) by decide +kernel]
  simp only [List.all_append,check2L0,check2L1,check2L2,check2L3,Bool.and_self]
theorem h3 : Saved s 3 w3 d3 := advance h2 (by decide) rows2
#print axioms h3
