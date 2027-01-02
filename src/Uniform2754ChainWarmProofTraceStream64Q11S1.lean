import Uniform2754ChainWarmProofTraceStream64Q11S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [15290848649117867337940922951539016836263286897916487,1950612404260023151805777173665293574358021655359749,43091351626430933888335098091650429048610820250860,179838712512746142091549380319698248554359945995,354320007465885180908570924276879707159531842,410117292289832991787530026370568746074084,304587721139588603759156668984457131479,150251441105554957624566531513525415,49220906586798596304192288467155,10214033694320677843251809678,0,0]
def low1 := [0,13364814021155545027211693,0,0,0,18965130412911193455744641,79740995356454498361943228,293188459439978341790210449,105226012291721097580919309,15451799883312069721412629,0,0]
def wild2 := [46915531947293749939220417835910877,24809845271140589401093380065248872,4083744915628634414855702812017078,814854055733556906911324828935119,151499660140167127525077665464524,20299909951539644473295161549957,1901359665801502729570215664682,123191122366600121649762720318,5340743396635232019520734426,145374269812234277659768821,1340999972915013816317192,161795038344321885873]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem check1L0 : List.all [0,1] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L1 : List.all [2,3] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L2 : List.all [4,5] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L3 : List.all [6,7] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L4 : List.all [8,9] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L5 : List.all [10,11] (part s 1 w1 cached1) = true := by decide +kernel
theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11]) by decide +kernel]
  simp only [List.all_append,check1L0,check1L1,check1L2,check1L3,check1L4,check1L5,Bool.and_self]
theorem fineAt1Block0 : List.map (gross (eligible w1) s.q) [0,1,2,3] = (kept1.drop 0).take 4 := by decide +kernel
theorem fineAt1Block1 : List.map (gross (eligible w1) s.q) [4,5,6,7] = (kept1.drop 4).take 4 := by decide +kernel
theorem fineAt1Block2 : List.map (gross (eligible w1) s.q) [8,9,10,11] = (kept1.drop 8).take 4 := by decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,fineAt1Block0,fineAt1Block1,fineAt1Block2]
  decide +kernel
theorem lowAt1Block0 : List.map (gross (reject w2 r1) s.q) [0,1,2,3] = (low1.drop 0).take 4 := by decide +kernel
theorem lowAt1Block1 : List.map (gross (reject w2 r1) s.q) [4,5,6,7] = (low1.drop 4).take 4 := by decide +kernel
theorem lowAt1Block2 : List.map (gross (reject w2 r1) s.q) [8,9,10,11] = (low1.drop 8).take 4 := by decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,lowAt1Block0,lowAt1Block1,lowAt1Block2]
  decide +kernel
theorem billAt1Block0 : List.map (bill1) [0,1,2,3] = (wild2.drop 0).take 4 := by decide +kernel
theorem billAt1Block1 : List.map (bill1) [4,5,6,7] = (wild2.drop 4).take 4 := by decide +kernel
theorem billAt1Block2 : List.map (bill1) [8,9,10,11] = (wild2.drop 8).take 4 := by decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,billAt1Block0,billAt1Block1,billAt1Block2]
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
