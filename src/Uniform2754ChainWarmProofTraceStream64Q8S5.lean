import Uniform2754ChainWarmProofTraceStreamProposal
namespace WarmCore.Intake.Light.Stream.Stream64Q8
set_option exponentiation.threshold 65536
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
section
section
section
section
section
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
end

def cached1 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 64 8 1 54588455008855657453175985 1)
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def d2 := nextLoss s 1 w1 r1 d1

theorem safe1 : limits s 1 w1 = true := by decide +kernel
theorem rows1 : (List.range 10).all (scan s.q (s.rank 1 w1) cached1) = true := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := extend h1 safe1 rows1
end

def cached2 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 64 8 1 54588455008855657453175985 2)
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def d3 := nextLoss s 2 w2 r2 d2

theorem safe2 : limits s 2 w2 = true := by decide +kernel
theorem rows2 : (List.range 10).all (scan s.q (s.rank 2 w2) cached2) = true := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := extend h2 safe2 rows2
end

def cached3 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 64 8 1 54588455008855657453175985 3)
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def d4 := nextLoss s 3 w3 r3 d3

theorem safe3 : limits s 3 w3 = true := by decide +kernel
theorem rows3 : (List.range 10).all (scan s.q (s.rank 3 w3) cached3) = true := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := extend h3 safe3 rows3
end

def cached4 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 64 8 1 54588455008855657453175985 4)
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def d5 := nextLoss s 4 w4 r4 d4

theorem safe4 : limits s 4 w4 = true := by decide +kernel
theorem rows4 : (List.range 10).all (scan s.q (s.rank 4 w4) cached4) = true := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := extend h4 safe4 rows4
end

def cached5 : Bank := Proposal.retrieve (eval% Proposal.cacheGrid 64 8 1 54588455008855657453175985 5)
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def d6 := nextLoss s 5 w5 r5 d5

theorem safe5 : limits s 5 w5 = true := by decide +kernel
theorem rows5 : (List.range 10).all (scan s.q (s.rank 5 w5) cached5) = true := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := extend h5 safe5 rows5
end WarmCore.Intake.Light.Stream.Stream64Q8
