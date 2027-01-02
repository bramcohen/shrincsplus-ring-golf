import Uniform2754ChainWarmProofTraceStream32Q15S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [99457935672332340172641242419231897993966276310233142,14886776717630820662030737373586445814950213863964358,392842660309022989594439490478965926280017866435573,2265065347975415930866496354355764327689110085787,6471601237647086442007780887746458450359254358,11412518950919465228832466232415098284795798,13711163023913468848028155418760605458075,11823362232037803480904016829833110496,7522849485249565168972891843331209,3472331955654912216309285390735,0,0,0,0,0,0]
def low1 := [26243494517302068402663762,13880629738832114910925910,21844984673709610774631538,37622771938442478081894893,37130909537121829588608248,38595827856545598238700896,49476091728170162594478748,25567071779983862282090978,18321073976777752108521373,4698170156485900658950481,0,0,0,0,0,0]
def wild2 := [10940188553602188915597488870320000926,8088506632953476376246120797743614124,2734314436932922268704094404662318199,753645835071691473947905594773736813,147149805793030088997133866710588996,19844473092323904025848307821766192,1862652570566585765285861579271330,120659500916170147794948346123836,5158867838408900516966352513823,129054445211329342480519362550,1366570912662539835711712296,798133174781252121419941,334243373193942241288,95065837118138550,16463114971943,1311330631]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15])))))))))))))))) by decide +kernel]
  iterate 15 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
