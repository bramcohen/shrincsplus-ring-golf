import Uniform2754ChainWarmProofTraceStream32Q14S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [88567852856763269739324690047535196121574383585411,10806723468178201413875869831708115881107433295539,320180948440904977513838946031452743119006839823,1939252264945578150698605432484439453460353457,5727810148208844874253649105002991314022090,10317245773142241810851640301062402924715,12507280551785587416562316677634438884,10732019192029842897369799302961493,6680127463375915256679685075578,2947980169551718057281221369,0,0,0,0,0]
def low2 := [146128083908284423311581847,160563132893698081586497016,151401303822233055714139305,88994974574327686253074157,82481408979436747671574547,79959698130618279357488242,53077341307775505001371781,31370643319934792891200842,10053672834754953493778175,845975997721094336216193,0,0,0,0,0]
def wild3 := [89783476434129042040381731559470995,38266015557478904869311204340109712,3501735136660690805913263915128328,331535905118141353931920272650679,50481626802073192323341740300930,6620315570978135527611277194007,619024325838277702433614990873,40055324748381410792289621631,1717422419647195295046978816,43399197787545921082328028,447530354517625190588684,212042537114943377576,67488614787838207,12959557706006,1135794339]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14]))))))))))))))) by decide +kernel]
  iterate 14 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
