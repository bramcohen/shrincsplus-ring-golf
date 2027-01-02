import Uniform2754ChainWarmProofTraceStream64Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [14182146948366143198760672433574896188332069,1793370308163198590083271653757624731062107,53577092924879115968934905483032025383377,304898973426183748208268506157036706495,830431715453512848172759614822855808,1358913000677645385949022799881988,1473229765037500878649300007311,1010396968370795064451129494,0,0,0,0,0,0]
def low4 := [3523556949485141706694096040,4264905315156717237111857241,2829808356720161484739452945,1717040681606941065636496469,1224405606964890520580434750,540307158209357706668320256,161726593269382840554449266,1026901928505479910475164,551814196259915499791,205357883348631094,0,0,0,0]
def wild5 := [98900477480344952298219359151,24014599268627267714465753611,3784102713265584788349907681,1749730713758492741721899855,1227646820901527422832663912,540704651595360160534355192,161763332401774128670635504,1029272043999477114127173,652810386245596817451,2717538763063505359,26259271017328618,9415397509064,2014512954,194928]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem check4L0 : List.all [0,1] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L1 : List.all [2,3] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L2 : List.all [4,5] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L3 : List.all [6,7] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L4 : List.all [8,9] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L5 : List.all [10,11] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L6 : List.all [12,13] (part s 4 w4 cached4) = true := by decide +kernel
theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check4L0,check4L1,check4L2,check4L3,check4L4,check4L5,check4L6,Bool.and_self]
theorem fineAt4Block0 : List.map (gross (eligible w4) s.q) [0,1,2,3] = (kept4.drop 0).take 4 := by decide +kernel
theorem fineAt4Block1 : List.map (gross (eligible w4) s.q) [4,5,6,7] = (kept4.drop 4).take 4 := by decide +kernel
theorem fineAt4Block2 : List.map (gross (eligible w4) s.q) [8,9,10,11] = (kept4.drop 8).take 4 := by decide +kernel
theorem fineAt4Block3 : List.map (gross (eligible w4) s.q) [12,13] = (kept4.drop 12).take 2 := by decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt4Block0,fineAt4Block1,fineAt4Block2,fineAt4Block3]
  decide +kernel
theorem lowAt4Block0 : List.map (gross (reject w5 r4) s.q) [0,1,2,3] = (low4.drop 0).take 4 := by decide +kernel
theorem lowAt4Block1 : List.map (gross (reject w5 r4) s.q) [4,5,6,7] = (low4.drop 4).take 4 := by decide +kernel
theorem lowAt4Block2 : List.map (gross (reject w5 r4) s.q) [8,9,10,11] = (low4.drop 8).take 4 := by decide +kernel
theorem lowAt4Block3 : List.map (gross (reject w5 r4) s.q) [12,13] = (low4.drop 12).take 2 := by decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt4Block0,lowAt4Block1,lowAt4Block2,lowAt4Block3]
  decide +kernel
theorem billAt4Block0 : List.map (bill4) [0,1,2,3] = (wild5.drop 0).take 4 := by decide +kernel
theorem billAt4Block1 : List.map (bill4) [4,5,6,7] = (wild5.drop 4).take 4 := by decide +kernel
theorem billAt4Block2 : List.map (bill4) [8,9,10,11] = (wild5.drop 8).take 4 := by decide +kernel
theorem billAt4Block3 : List.map (bill4) [12,13] = (wild5.drop 12).take 2 := by decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt4Block0,billAt4Block1,billAt4Block2,billAt4Block3]
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
