import Uniform2754ChainWarmProofTraceStreamFast
namespace WarmCore.Intake.Light.Stream.Stream64Q10
set_option exponentiation.threshold 65536
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
section
section
section
section
section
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
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 10 1 39830474496120479485986522 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def d2 := nextLoss s 1 w1 r1 d1

theorem check1L0 : List.all [0,1,2] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L1 : List.all [3,4,5] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L2 : List.all [6,7,8] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L3 : List.all [9,10] (part s 1 w1 cached1) = true := by decide +kernel
theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1,2] ++ [3,4,5] ++ [6,7,8] ++ [9,10]) by decide +kernel]
  simp only [List.all_append,check1L0,check1L1,check1L2,check1L3,Bool.and_self]
theorem h2 : Saved s 2 w2 d2 := advance h1 (by decide) rows1
end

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
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 10 1 39830474496120479485986522 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def d4 := nextLoss s 3 w3 r3 d3

theorem check3L0 : List.all [0,1,2] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L1 : List.all [3,4,5] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L2 : List.all [6,7,8] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L3 : List.all [9,10] (part s 3 w3 cached3) = true := by decide +kernel
theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0,1,2] ++ [3,4,5] ++ [6,7,8] ++ [9,10]) by decide +kernel]
  simp only [List.all_append,check3L0,check3L1,check3L2,check3L3,Bool.and_self]
theorem h4 : Saved s 4 w4 d4 := advance h3 (by decide) rows3
end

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
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 10 1 39830474496120479485986522 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def d6 := nextLoss s 5 w5 r5 d5

theorem check5L0 : List.all [0,1,2] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L1 : List.all [3,4,5] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L2 : List.all [6,7,8] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L3 : List.all [9,10] (part s 5 w5 cached5) = true := by decide +kernel
theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0,1,2] ++ [3,4,5] ++ [6,7,8] ++ [9,10]) by decide +kernel]
  simp only [List.all_append,check5L0,check5L1,check5L2,check5L3,Bool.and_self]
theorem h6 : Saved s 6 w6 d6 := advance h5 (by decide) rows5
end WarmCore.Intake.Light.Stream.Stream64Q10
