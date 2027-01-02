import Uniform2754ChainWarmProofTraceStream16Q14S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [385493212517458620401792934173553314130437142349024,48247891066507774035490093112177493312560072074894,1453526150702247696514550347225275946763201741225,9117743422855722631314856275638059884424843406,27962899052768516727791820474604120007843398,52349141083462592603243403509446130601844,65986080154684547864211912894374729304,58885590988320719688818000290108481,38122658841777260192928014595988,17491210772519378777058483343,0,0,0,0,0]
def low2 := [48619206273096705996829471,55633701883362266401292663,60561612305201896666294576,62550729249695012565141541,51272148452506462989491999,34062898950889158580818943,29099606887161010989253531,15673101362898733063488525,9711702850546497698601284,571192851107238870198611,0,0,0,0,0]
def wild3 := [362027388500458200278227067252760149,162019924522674801990229168617967085,15337724938348293291078998061351253,1504363652907127974209971506195183,231065577738896639766291713462845,30315063165152987024836939929524,2833655945939882145047409226615,183189779864054969892901423204,7820762543360644607724610824,195160374927910926911377194,2046019097389762535169983,971112270566389058588,309623608067761993,59559260705315,5228935633]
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
