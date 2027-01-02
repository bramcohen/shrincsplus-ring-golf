import Uniform2754ChainWarmProofTraceStream64Q12S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [15996751977600106031625785394198521269043928666786,1793748529466114912164233677538886562249152317922,50067771633833715433599893388154080730864754258,253399572858868918464225784071637080263298008,606847264548602170659859391683176211484615,862992014350363444805814218078799704520,801358326278860541514547224947440382,507280311009037976019110440716450,221651633245692729840163640049,53168653522924805788382628,0,0,0]
def low2 := [1395020153046050842073516793,1982440385396077382301731362,2061644973343446499048920714,1681716038234736207701743800,1319995209838785355749013662,1244710600076895020345901674,520575034233463019214099013,282301074220007921867094096,54993263689163529931746736,73643491866788396128620,0,0,0]
def wild3 := [2484320969338440626212503214736075,859753408314712557749138114780775,67082753216255926440458168419614,5502941523013304010481645335281,821109033581577398807322539399,108673659102852561101656064830,10559377660574145361273646362,930899149980183523762745425,82618499820631035194062437,759582891515638081736959,7123647423064048022003,1714501868932354413,184566472951898]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem check2L0 : List.all [0,1] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L1 : List.all [2,3] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L2 : List.all [4,5] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L3 : List.all [6,7] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L4 : List.all [8,9] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L5 : List.all [10,11] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L6 : List.all [12] (part s 2 w2 cached2) = true := by decide +kernel
theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12]) by decide +kernel]
  simp only [List.all_append,check2L0,check2L1,check2L2,check2L3,check2L4,check2L5,check2L6,Bool.and_self]
theorem fineAt2Block0 : List.map (gross (eligible w2) s.q) [0,1,2,3] = (kept2.drop 0).take 4 := by decide +kernel
theorem fineAt2Block1 : List.map (gross (eligible w2) s.q) [4,5,6,7] = (kept2.drop 4).take 4 := by decide +kernel
theorem fineAt2Block2 : List.map (gross (eligible w2) s.q) [8,9,10,11] = (kept2.drop 8).take 4 := by decide +kernel
theorem fineAt2Block3 : List.map (gross (eligible w2) s.q) [12] = (kept2.drop 12).take 1 := by decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,fineAt2Block0,fineAt2Block1,fineAt2Block2,fineAt2Block3]
  decide +kernel
theorem lowAt2Block0 : List.map (gross (reject w3 r2) s.q) [0,1,2,3] = (low2.drop 0).take 4 := by decide +kernel
theorem lowAt2Block1 : List.map (gross (reject w3 r2) s.q) [4,5,6,7] = (low2.drop 4).take 4 := by decide +kernel
theorem lowAt2Block2 : List.map (gross (reject w3 r2) s.q) [8,9,10,11] = (low2.drop 8).take 4 := by decide +kernel
theorem lowAt2Block3 : List.map (gross (reject w3 r2) s.q) [12] = (low2.drop 12).take 1 := by decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,lowAt2Block0,lowAt2Block1,lowAt2Block2,lowAt2Block3]
  decide +kernel
theorem billAt2Block0 : List.map (bill2) [0,1,2,3] = (wild3.drop 0).take 4 := by decide +kernel
theorem billAt2Block1 : List.map (bill2) [4,5,6,7] = (wild3.drop 4).take 4 := by decide +kernel
theorem billAt2Block2 : List.map (bill2) [8,9,10,11] = (wild3.drop 8).take 4 := by decide +kernel
theorem billAt2Block3 : List.map (bill2) [12] = (wild3.drop 12).take 1 := by decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,billAt2Block0,billAt2Block1,billAt2Block2,billAt2Block3]
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
