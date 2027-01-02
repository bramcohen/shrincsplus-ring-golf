import Uniform2754ChainWarmProofTraceStream32Q19S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [162523799906855444444894725128202082622642385501398642,26280899612980393224534854923334562214716630438135631,763375901276076843934024867016881850378945033320632,5546481017396222302954610942346727083906553131250,20709019141050163878714409492171345361602657031,49122513445309550285840126988801319604713646,81773012568630253109381706581384597886940,101013203596398926693815945094906164416,95673561412045675242048515323363695,67657242550481027236505154134140,0,0,0,0,0,0,0,0,0,0]
def low1 := [986251046460774386078946965,1136569444961371656453711304,780162648959851950540728612,866439220563811727152499772,706264332807542840911022273,631078343992883599227713590,378775958526407833164252906,258711115677568318969070870,143363776391698752234402023,46117400370291747430672025,0,0,0,0,0,0,0,0,0,0]
def wild2 := [317536649396210990025382916407313171037,242193924126046987106461230331762464995,85433370694784164718160063992724303475,23807729525048712112756956733676605474,4660111983036699871607278528223661960,629400558541299803845723638372909673,59153934821567342869525688688473786,3837900854479465166442447462261035,164571502723029342666520439163405,4145990389577814679485210506546,44959622721867794605920825405,46232876295274892517083901,37935433092550705458652,24697057386687014812,12601882102865670,4934597956043,1432157362,290332,38,2]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18] ++ ([19])))))))))))))))))))) by decide +kernel]
  iterate 19 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
