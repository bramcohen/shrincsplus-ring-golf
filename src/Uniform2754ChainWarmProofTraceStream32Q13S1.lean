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

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
