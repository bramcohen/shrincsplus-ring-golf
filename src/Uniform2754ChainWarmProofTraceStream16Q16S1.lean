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

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16]))))))))))))))))) by decide +kernel]
  iterate 16 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
