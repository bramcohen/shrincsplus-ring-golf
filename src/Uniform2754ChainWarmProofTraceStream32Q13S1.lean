import Uniform2754ChainWarmProofTraceStream32Q13S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [74152974714301540623401955880896784322511676085610745,10615568470023082702184274396413365282351022468366401,264693039162895205637973910315719980754363100577312,1318914993258466702798438067845156101455507995636,3176086701756284291222244963320162820267612472,4618011411491193544682375176060427443821599,4464300383790457443205636759907883246940,3008029140715167609133107102618659902,1441306548764512952646192144972483,481535684382262882890582879516,0,0,0,0]
def low1 := [0,0,1361531508504021042357880,1515957172249420275591608,3302825972304297988514960,8727525686589216254617145,2798886616616147624377235,9553375412457374067712719,6964160814096124908847103,2387968450157584058761842,0,0,0,0]
def wild2 := [1123495785643551337767294776500132884,814100867027880695425539515010056925,267334107088579623984514079348510840,73105733124140583028319642989219339,14249727197445933860537777554443073,1919935643394013967284181415363026,180074150656280118758316090037332,11654768654115325259307263839412,497523398449330400394612624784,12401455462638654164491995617,129690019523609451378726640,46117062328500823805901,9788519461042730470,939829075326465]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem check1L0 : List.all [0,1] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L1 : List.all [2,3] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L2 : List.all [4,5] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L3 : List.all [6,7] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L4 : List.all [8,9] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L5 : List.all [10,11] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L6 : List.all [12,13] (part s 1 w1 cached1) = true := by decide +kernel
theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check1L0,check1L1,check1L2,check1L3,check1L4,check1L5,check1L6,Bool.and_self]
theorem fineAt1Block0 : List.map (gross (eligible w1) s.q) [0,1,2,3] = (kept1.drop 0).take 4 := by decide +kernel
theorem fineAt1Block1 : List.map (gross (eligible w1) s.q) [4,5,6,7] = (kept1.drop 4).take 4 := by decide +kernel
theorem fineAt1Block2 : List.map (gross (eligible w1) s.q) [8,9,10,11] = (kept1.drop 8).take 4 := by decide +kernel
theorem fineAt1Block3 : List.map (gross (eligible w1) s.q) [12,13] = (kept1.drop 12).take 2 := by decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt1Block0,fineAt1Block1,fineAt1Block2,fineAt1Block3]
  decide +kernel
theorem lowAt1Block0 : List.map (gross (reject w2 r1) s.q) [0,1,2,3] = (low1.drop 0).take 4 := by decide +kernel
theorem lowAt1Block1 : List.map (gross (reject w2 r1) s.q) [4,5,6,7] = (low1.drop 4).take 4 := by decide +kernel
theorem lowAt1Block2 : List.map (gross (reject w2 r1) s.q) [8,9,10,11] = (low1.drop 8).take 4 := by decide +kernel
theorem lowAt1Block3 : List.map (gross (reject w2 r1) s.q) [12,13] = (low1.drop 12).take 2 := by decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt1Block0,lowAt1Block1,lowAt1Block2,lowAt1Block3]
  decide +kernel
theorem billAt1Block0 : List.map (bill1) [0,1,2,3] = (wild2.drop 0).take 4 := by decide +kernel
theorem billAt1Block1 : List.map (bill1) [4,5,6,7] = (wild2.drop 4).take 4 := by decide +kernel
theorem billAt1Block2 : List.map (bill1) [8,9,10,11] = (wild2.drop 8).take 4 := by decide +kernel
theorem billAt1Block3 : List.map (bill1) [12,13] = (wild2.drop 12).take 2 := by decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt1Block0,billAt1Block1,billAt1Block2,billAt1Block3]
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
