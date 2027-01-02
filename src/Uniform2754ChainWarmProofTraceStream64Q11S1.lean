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

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11])))))) by decide +kernel]
  iterate 5 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
