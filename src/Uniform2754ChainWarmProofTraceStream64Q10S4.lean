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

theorem check4L0 : List.all [0,1,2] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L1 : List.all [3,4,5] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L2 : List.all [6,7,8] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L3 : List.all [9,10] (part s 4 w4 cached4) = true := by decide +kernel
theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1,2] ++ [3,4,5] ++ [6,7,8] ++ [9,10]) by decide +kernel]
  simp only [List.all_append,check4L0,check4L1,check4L2,check4L3,Bool.and_self]
theorem h5 : Saved s 5 w5 d5 := advance h4 (by decide) rows4
#print axioms h5
