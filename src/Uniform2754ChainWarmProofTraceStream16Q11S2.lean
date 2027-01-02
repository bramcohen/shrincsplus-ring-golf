import Uniform2754ChainWarmProofTraceStream16Q11S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [205188079603069730347755121105697716261154373640115,23345084256203886951598441821366653888422144426519,655300135216045477531296182669957870393620379057,3204979669155701131252454943390461995471298111,7305074473593134121739990544249961218821902,9722042591299415643842172057915552911921,8270177959589556199361335771606200623,4660043500975578695379449730804496,1740061142426960572237235319197,409813748060408451077494180,0,0]
def low2 := [0,0,0,0,0,553838085526093517961336,4386437728895522397813549,3879482454521120135953544,1669312011138616187770397,451759070308814879760435,0,0]
def wild3 := [4138015713110651118506794168708113,1821867482850860140883006367757927,165576233057207934397235186681127,15596224901532364461901298122612,2385651328363674290093849947932,312865293845999845299842193934,29212407682435672722720787220,1888797820897758681611359360,81813843670522107547569492,2435728214444639859625399,20457222068364769561004,2495012691686441481]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11])))))) by decide +kernel]
  iterate 5 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
