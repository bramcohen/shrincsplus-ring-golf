import Uniform2754ChainWarmProofTraceStream64Q11S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [7831522916996324023601869280968369968613953,934686854236910390825617940396830752340073,26744524261978465658453582640164054964239,128103562228204732499884450614007572053,283691862314199284564555998347722865,365345324914012873850042611995831,299746866080137147999943046124,120683615876698227319867466,0,0,0,0]
def low4 := [1771883231646600521621127715,1730632506799797268989938939,1862426761153357459668993460,1218183672402995321740066240,688190971010844133358269406,314139046358354563945996038,84024343716543867057363173,138689162794718377087054,50060287663543693508,11394278815801949,0,0]
def wild5 := [5556824213824069679529107383,2654535291582733543665496738,1926941170363514753134030693,1221373673710932324806952090,688377715817333109600436834,314153807504727570142470197,84025553013542791050954597,138765458846506180474089,53296150360544309207,91518616333098475,826572701675794,100734732019]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem check4L0 : List.all [0,1] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L1 : List.all [2,3] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L2 : List.all [4,5] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L3 : List.all [6,7] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L4 : List.all [8,9] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L5 : List.all [10,11] (part s 4 w4 cached4) = true := by decide +kernel
theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11]) by decide +kernel]
  simp only [List.all_append,check4L0,check4L1,check4L2,check4L3,check4L4,check4L5,Bool.and_self]
theorem fineAt4Block0 : List.map (gross (eligible w4) s.q) [0,1,2,3] = (kept4.drop 0).take 4 := by decide +kernel
theorem fineAt4Block1 : List.map (gross (eligible w4) s.q) [4,5,6,7] = (kept4.drop 4).take 4 := by decide +kernel
theorem fineAt4Block2 : List.map (gross (eligible w4) s.q) [8,9,10,11] = (kept4.drop 8).take 4 := by decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,fineAt4Block0,fineAt4Block1,fineAt4Block2]
  decide +kernel
theorem lowAt4Block0 : List.map (gross (reject w5 r4) s.q) [0,1,2,3] = (low4.drop 0).take 4 := by decide +kernel
theorem lowAt4Block1 : List.map (gross (reject w5 r4) s.q) [4,5,6,7] = (low4.drop 4).take 4 := by decide +kernel
theorem lowAt4Block2 : List.map (gross (reject w5 r4) s.q) [8,9,10,11] = (low4.drop 8).take 4 := by decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,lowAt4Block0,lowAt4Block1,lowAt4Block2]
  decide +kernel
theorem billAt4Block0 : List.map (bill4) [0,1,2,3] = (wild5.drop 0).take 4 := by decide +kernel
theorem billAt4Block1 : List.map (bill4) [4,5,6,7] = (wild5.drop 4).take 4 := by decide +kernel
theorem billAt4Block2 : List.map (bill4) [8,9,10,11] = (wild5.drop 8).take 4 := by decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,billAt4Block0,billAt4Block1,billAt4Block2]
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
