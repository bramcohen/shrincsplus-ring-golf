import Uniform2754ChainWarmProofTraceStream32Q11S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [48242216547490681025423179820781437712571583507869,5328612762887249668304375870944625976007180844287,146793002963323762529667008456347166211652694926,692073093640831799444169347534312731325386441,1517194885791767970411878133566843937294242,1940498723272698826565325796389823880741,1585835090748813772314383471665529727,858335902815057201144052151998145,307849334677619334405477441919,69288743064305323343582304,0,0]
def low2 := [1570787360777596670724734,1739253144848085248231015,1506614184029895282152985,2913455699783120908020348,3681992921442204235797277,11484609026134855601064627,20900803575580507534963281,7232008099475384314927413,3098962363662113059443411,76152846352133127710594,0,0]
def wild3 := [1044453551698286737326944331794610,435864889118021531685210947777833,38269045444273262036161170141439,3482833288931242781782114693784,528733949726057955753868596391,69338881594827170572268769993,6495336417504408472467338844,425215283590246575110028134,20879666448845298087222756,516566248343952110103048,4542892476048180145312,552954753870663387]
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
