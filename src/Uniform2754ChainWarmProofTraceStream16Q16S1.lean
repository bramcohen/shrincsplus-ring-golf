import Uniform2754ChainWarmProofTraceStream16Q16S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [436511975893176152307318378187263083260668901392338171,75470844124513353053063159295209921071757187586274068,2159151469163235842353636942406651504401959344719351,12948056189030334628790455788769269708607272698624,38129816553227986907383709364730546381923705304,69346343410658758665584042577785361955254982,86436365284962296081777003339525314032371,78096583655651677417385543484884266277,52753445227667476661454640573106040,26079433267041465540019621028133,0,0,0,0,0,0,0]
def low1 := [20799871477592014289255471,19528196620555744651743690,25151995226344861402561493,29108446630470434271880949,25634643935894331098292978,31691556466036557478468791,38208682747734614599095056,37393955706500924821778585,20823585231096989397441013,6764802216092343599080222,0,0,0,0,0,0,0]
def wild2 := [74463337137313487875688640705284468252,68982536349350305056079168440074118051,30297101225531509907474366521744233063,8926764953421055708686053413518128538,1760082096648836977916186502192115924,237777036417489613577561746487505091,22339019973760022220809192960137659,1448625034838241295723616818211665,62031675969540325565425572920679,1555828476843138652856081911965,16591079376231629683435433542,11556271497698900734174557,6013982166912092064832,2267891042941499155,585949686489305,92862103345,6812094]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem check1L0 : List.all [0] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L1 : List.all [1] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L2 : List.all [2] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L3 : List.all [3] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L4 : List.all [4] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L5 : List.all [5] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L6 : List.all [6] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L7 : List.all [7] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L8 : List.all [8] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L9 : List.all [9] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L10 : List.all [10] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L11 : List.all [11] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L12 : List.all [12] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L13 : List.all [13] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L14 : List.all [14] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L15 : List.all [15] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L16 : List.all [16] (part s 1 w1 cached1) = true := by decide +kernel
theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16]) by decide +kernel]
  simp only [List.all_append,check1L0,check1L1,check1L2,check1L3,check1L4,check1L5,check1L6,check1L7,check1L8,check1L9,check1L10,check1L11,check1L12,check1L13,check1L14,check1L15,check1L16,Bool.and_self]
theorem fineAt1Block0 : List.map (gross (eligible w1) s.q) [0,1] = (kept1.drop 0).take 2 := by decide +kernel
theorem fineAt1Block1 : List.map (gross (eligible w1) s.q) [2,3] = (kept1.drop 2).take 2 := by decide +kernel
theorem fineAt1Block2 : List.map (gross (eligible w1) s.q) [4,5] = (kept1.drop 4).take 2 := by decide +kernel
theorem fineAt1Block3 : List.map (gross (eligible w1) s.q) [6,7] = (kept1.drop 6).take 2 := by decide +kernel
theorem fineAt1Block4 : List.map (gross (eligible w1) s.q) [8,9] = (kept1.drop 8).take 2 := by decide +kernel
theorem fineAt1Block5 : List.map (gross (eligible w1) s.q) [10,11] = (kept1.drop 10).take 2 := by decide +kernel
theorem fineAt1Block6 : List.map (gross (eligible w1) s.q) [12,13] = (kept1.drop 12).take 2 := by decide +kernel
theorem fineAt1Block7 : List.map (gross (eligible w1) s.q) [14,15] = (kept1.drop 14).take 2 := by decide +kernel
theorem fineAt1Block8 : List.map (gross (eligible w1) s.q) [16] = (kept1.drop 16).take 1 := by decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,fineAt1Block0,fineAt1Block1,fineAt1Block2,fineAt1Block3,fineAt1Block4,fineAt1Block5,fineAt1Block6,fineAt1Block7,fineAt1Block8]
  decide +kernel
theorem lowAt1Block0 : List.map (gross (reject w2 r1) s.q) [0,1] = (low1.drop 0).take 2 := by decide +kernel
theorem lowAt1Block1 : List.map (gross (reject w2 r1) s.q) [2,3] = (low1.drop 2).take 2 := by decide +kernel
theorem lowAt1Block2 : List.map (gross (reject w2 r1) s.q) [4,5] = (low1.drop 4).take 2 := by decide +kernel
theorem lowAt1Block3 : List.map (gross (reject w2 r1) s.q) [6,7] = (low1.drop 6).take 2 := by decide +kernel
theorem lowAt1Block4 : List.map (gross (reject w2 r1) s.q) [8,9] = (low1.drop 8).take 2 := by decide +kernel
theorem lowAt1Block5 : List.map (gross (reject w2 r1) s.q) [10,11] = (low1.drop 10).take 2 := by decide +kernel
theorem lowAt1Block6 : List.map (gross (reject w2 r1) s.q) [12,13] = (low1.drop 12).take 2 := by decide +kernel
theorem lowAt1Block7 : List.map (gross (reject w2 r1) s.q) [14,15] = (low1.drop 14).take 2 := by decide +kernel
theorem lowAt1Block8 : List.map (gross (reject w2 r1) s.q) [16] = (low1.drop 16).take 1 := by decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,lowAt1Block0,lowAt1Block1,lowAt1Block2,lowAt1Block3,lowAt1Block4,lowAt1Block5,lowAt1Block6,lowAt1Block7,lowAt1Block8]
  decide +kernel
theorem billAt1Block0 : List.map (bill1) [0,1] = (wild2.drop 0).take 2 := by decide +kernel
theorem billAt1Block1 : List.map (bill1) [2,3] = (wild2.drop 2).take 2 := by decide +kernel
theorem billAt1Block2 : List.map (bill1) [4,5] = (wild2.drop 4).take 2 := by decide +kernel
theorem billAt1Block3 : List.map (bill1) [6,7] = (wild2.drop 6).take 2 := by decide +kernel
theorem billAt1Block4 : List.map (bill1) [8,9] = (wild2.drop 8).take 2 := by decide +kernel
theorem billAt1Block5 : List.map (bill1) [10,11] = (wild2.drop 10).take 2 := by decide +kernel
theorem billAt1Block6 : List.map (bill1) [12,13] = (wild2.drop 12).take 2 := by decide +kernel
theorem billAt1Block7 : List.map (bill1) [14,15] = (wild2.drop 14).take 2 := by decide +kernel
theorem billAt1Block8 : List.map (bill1) [16] = (wild2.drop 16).take 1 := by decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,billAt1Block0,billAt1Block1,billAt1Block2,billAt1Block3,billAt1Block4,billAt1Block5,billAt1Block6,billAt1Block7,billAt1Block8]
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
