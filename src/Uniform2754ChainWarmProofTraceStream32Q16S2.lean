import Uniform2754ChainWarmProofTraceStream32Q16S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [125132259027186758478781122304105133848277608989152,16168167354322733709958567630806478683199757316281,499719895369530410346548632707910914056108181830,3454323697345435254583082609286172534020275196,11913340025523243653877639460149892361515282,25534409098025512398316559139580962551595,37585354597477123532312866295264246011,40094188534600150885443202991950590,31922898082985906492561205243506,18479529244544883261802303003,0,0,0,0,0,0,0]
def low2 := [362302949478396641994110581,352140002142455294136003561,249192172639824996841599191,213246603130097064600595325,248384887943749722607692726,142045767331245070802770187,121707904218786403627794550,69155948230010484862128378,32751665774005303760684188,7359810912654082271538941,0,0,0,0,0,0,0]
def wild3 := [726028872089551095669616035361304163,312841913544232191951115632660458313,29349249866399614340103572976469697,2841589952294900494742457195441011,433119454316063577777662879971606,56789549909018094440621465910390,5312744019894409558306501714039,343894896949633387003202279143,14723724858559172891676221621,374892414708843366446033769,3913197735818029440319773,2743601949087353832021,1437125055951018952,545469034778072,141844671502,22624955,1672]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16]))))))))))))))))) by decide +kernel]
  iterate 16 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
