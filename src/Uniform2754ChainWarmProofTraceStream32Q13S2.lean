import Uniform2754ChainWarmProofTraceStream32Q13S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [73322842538230743320718315571810783074778640962667,8672365412163234040585995953347497230133011301995,251147186156763402646000843244113150634007687989,1410883394122672109467988231373791132425816438,3812874993213592385011215252443501163558665,6209155533261266091058637314659081551990,6714441516872623793198362163799148621,5055957072454709706428618291393367,2704729373848304536172200639713,1001201770895633578891199306,0,0,0,0]
def low2 := [50958298830303923562053813,64440122204204515985949358,70303346010467994251079623,70328476337322212029318873,76065660006731429931060035,41787599882802574669560075,31521360988542142423606392,19422891268577721712571578,6895757757244787100904896,1170161548444342806620692,0,0,0,0]
def wild3 := [25815499110983271788137819395224995,10934786764587867190081810253775849,987589012112465203024982840925906,92363130701890700562840316174485,14052924397881785066295129039514,1842994077968330048010986990498,172285164865502536527330696413,11152368396751745016731097874,481401404751942174223679659,12973109271519178161433501,123350489327246679286560,44183313816542903001,9444490153284790,913043956574]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem check2L0 : List.all [0,1] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L1 : List.all [2,3] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L2 : List.all [4,5] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L3 : List.all [6,7] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L4 : List.all [8,9] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L5 : List.all [10,11] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L6 : List.all [12,13] (part s 2 w2 cached2) = true := by decide +kernel
theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check2L0,check2L1,check2L2,check2L3,check2L4,check2L5,check2L6,Bool.and_self]
theorem fineAt2Block0 : List.map (gross (eligible w2) s.q) [0,1,2,3] = (kept2.drop 0).take 4 := by decide +kernel
theorem fineAt2Block1 : List.map (gross (eligible w2) s.q) [4,5,6,7] = (kept2.drop 4).take 4 := by decide +kernel
theorem fineAt2Block2 : List.map (gross (eligible w2) s.q) [8,9,10,11] = (kept2.drop 8).take 4 := by decide +kernel
theorem fineAt2Block3 : List.map (gross (eligible w2) s.q) [12,13] = (kept2.drop 12).take 2 := by decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt2Block0,fineAt2Block1,fineAt2Block2,fineAt2Block3]
  decide +kernel
theorem lowAt2Block0 : List.map (gross (reject w3 r2) s.q) [0,1,2,3] = (low2.drop 0).take 4 := by decide +kernel
theorem lowAt2Block1 : List.map (gross (reject w3 r2) s.q) [4,5,6,7] = (low2.drop 4).take 4 := by decide +kernel
theorem lowAt2Block2 : List.map (gross (reject w3 r2) s.q) [8,9,10,11] = (low2.drop 8).take 4 := by decide +kernel
theorem lowAt2Block3 : List.map (gross (reject w3 r2) s.q) [12,13] = (low2.drop 12).take 2 := by decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt2Block0,lowAt2Block1,lowAt2Block2,lowAt2Block3]
  decide +kernel
theorem billAt2Block0 : List.map (bill2) [0,1,2,3] = (wild3.drop 0).take 4 := by decide +kernel
theorem billAt2Block1 : List.map (bill2) [4,5,6,7] = (wild3.drop 4).take 4 := by decide +kernel
theorem billAt2Block2 : List.map (bill2) [8,9,10,11] = (wild3.drop 8).take 4 := by decide +kernel
theorem billAt2Block3 : List.map (bill2) [12,13] = (wild3.drop 12).take 2 := by decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt2Block0,billAt2Block1,billAt2Block2,billAt2Block3]
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
