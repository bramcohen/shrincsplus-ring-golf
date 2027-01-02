import Uniform2754ChainWarmProofTraceStream16Q16S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [559372976362118872062762070018271409300834624,76887524020208647331028295930425497968129515,2443674104811397398868933519850626373359464,17157982222593924557123521724380270245077,59839155972551157744773009973472569706,129348211630254600308854542781219691,191658748472902135491339239948887,205492204502789541123957339317,154104542136318669861908528,0,0,0,0,0,0,0,0]
def low4 := [227241305699282586898964466,265713823749553816687901559,196521247995503825114900995,134752791908853334282970780,123571656968760743754021630,84637676000251547043474369,43169146989535966204306098,16009099061512627096096693,166144642863616823967489,96447609118834422806,0,0,0,0,0,0,0]
def wild5 := [48664939623165844791023596282143,10831197316813215376357922416864,542300472997299679208346602021,19723822171936276473906126085,2282731164379442650054447934,361994699242797847418462997,69092811072389756274932672,17686882382156418305583482,237837908951617243274545,1890122022769509282760,19102075954199277318,13407025719864700,7029840987362,2670794878,695162,112,2]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16]))))))))))))))))) by decide +kernel]
  iterate 16 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
