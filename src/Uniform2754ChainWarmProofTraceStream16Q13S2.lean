import Uniform2754ChainWarmProofTraceStream16Q13S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [317091371055395888108720007030227651439518936835806,38519051518051768818974925416531847863176044153515,1134892868487695119839318319536135515308379728620,6606243385036138215282447991766591078135729724,18544829142958409412556334436664216202102473,31398030957812584481871339195730638667698,35314977462646586364520457677775824947,27664130010899174868121330596526479,15396833965416723307850990395994,5938642921382836226595757661,0,0,0,0]
def low2 := [15362003291477459672344996,13383172367994541636865100,16531308257581029905468852,20767118423307170553518360,29550375022466064907454733,26051567545426884715973790,12863082578274066655528517,11652260184096935848778048,4867484767526548413931425,1455547111016919258003080,0,0,0,0]
def wild3 := [103545758321683774731490298782136082,46132449614736601286316646610413067,4311370596605477953118109628107662,417616579107457877355106343461827,64072326839962424339529683785846,8405637643909557587590736905224,785429058777869021562856302741,50757743319882097691045685121,2166882873339966831807156118,55207778083571434295945934,561604259276581585612527,201528402754056715871,43156162209177214,4179658696500]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
