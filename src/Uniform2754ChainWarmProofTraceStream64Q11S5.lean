import Uniform2754ChainWarmProofTraceStream64Q11S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [6462694816790808508520643373184921175197,774144342683200371411312389015887271655,22197365302489600160847759258136797574,106885256654257762433641055093956137,237974638948673884433725796879835,307762568363199476822917192503,170203082613971996811700789,0,0,0,0,0]
def low5 := [1814773744090695622051515380,2016117931363368882084947910,1378943311869710697279589696,695717402277537422843864841,353269066342793189366275778,61166554103421622382572954,211734325724482353694245,115599444364169709818,41754713999760083,9508919283359,0,0]
def wild6 := [2164652716293989655655782649,2214755470206713152298295000,1401340043042903065314544956,696928725981041876020402610,353307078885721949583907652,61167260528129685978586536,211742120078037459860984,115691991659256867416,44506602578694353,76169482302779,686962617328,83743228]
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6

theorem check5L0 : List.all [0,1] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L1 : List.all [2,3] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L2 : List.all [4,5] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L3 : List.all [6,7] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L4 : List.all [8,9] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L5 : List.all [10,11] (part s 5 w5 cached5) = true := by decide +kernel
theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11]) by decide +kernel]
  simp only [List.all_append,check5L0,check5L1,check5L2,check5L3,check5L4,check5L5,Bool.and_self]
theorem fineAt5Block0 : List.map (gross (eligible w5) s.q) [0,1,2,3] = (kept5.drop 0).take 4 := by decide +kernel
theorem fineAt5Block1 : List.map (gross (eligible w5) s.q) [4,5,6,7] = (kept5.drop 4).take 4 := by decide +kernel
theorem fineAt5Block2 : List.map (gross (eligible w5) s.q) [8,9,10,11] = (kept5.drop 8).take 4 := by decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,fineAt5Block0,fineAt5Block1,fineAt5Block2]
  decide +kernel
theorem lowAt5Block0 : List.map (gross (reject w6 r5) s.q) [0,1,2,3] = (low5.drop 0).take 4 := by decide +kernel
theorem lowAt5Block1 : List.map (gross (reject w6 r5) s.q) [4,5,6,7] = (low5.drop 4).take 4 := by decide +kernel
theorem lowAt5Block2 : List.map (gross (reject w6 r5) s.q) [8,9,10,11] = (low5.drop 8).take 4 := by decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,lowAt5Block0,lowAt5Block1,lowAt5Block2]
  decide +kernel
theorem billAt5Block0 : List.map (bill5) [0,1,2,3] = (wild6.drop 0).take 4 := by decide +kernel
theorem billAt5Block1 : List.map (bill5) [4,5,6,7] = (wild6.drop 4).take 4 := by decide +kernel
theorem billAt5Block2 : List.map (bill5) [8,9,10,11] = (wild6.drop 8).take 4 := by decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,billAt5Block0,billAt5Block1,billAt5Block2]
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
