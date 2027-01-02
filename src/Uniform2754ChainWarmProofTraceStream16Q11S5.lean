import Uniform2754ChainWarmProofTraceStream16Q11S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [112887800523870038521644635995222441072951,13548886353338683868763035615237042365092,388940918957168151667575705415995077909,1877296213384983622961621542733085626,4189802766227839115483756949075118,5436881865682488671945603281179,4493400533309042310994437188,1808540804625062618305769,0,0,0,0]
def low5 := [22860341116629675358270317,21570085242472301938237609,23874564995628922387315208,13269745723356138576069440,9568043764539700358681080,4104769020940854686872715,700715808695150684939138,2037169175069733666712,736716340203674339,167992421647576,0,0]
def wild6 := [114635550155219744105341908,40724720073294121305832753,24986376469895579155410424,13316112749886099658997198,9570742960034110332007500,4104984961635876225382134,700733461737694151480169,2038281437371706439833,783876033730354466,1335570354068899,12043889487175,1468379591]
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6

theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11])))))) by decide +kernel]
  iterate 5 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
