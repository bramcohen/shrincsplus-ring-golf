import Uniform2754ChainWarmProofTraceStream64Q17S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [37355414936871697612107372976512123889727991148,5191055204528182957436421037263475684289717804,167004585133686812788512128413688731383305896,1242417581886929758032383666067297260872937,4643580917425832918380619965194014436155,10848350662469283348713461187075280570,17517996518714030182130088382397642,20658005002385943900448254234974,17211538539000157653605033494,0,0,0,0,0,0,0,0,0]
def low3 := [16053634942440244641733365789,15419364279703051737947141560,16920840967586708989316997764,9901361296047438987654654787,10641273146456349709418829603,5204837309350632858749625234,3839408914912493832629020954,1337234641303985859255162671,18284576217665437596963593,11776980431751083720715,0,0,0,0,0,0,0,0]
def wild4 := [3136488758468084698407649443167056,805276629534270584353570096683535,46878460698817536507332456733616,2382091310935176142959912624099,312253824534703801365371144752,44292900030553586160762292612,7495014702970373287847228993,1573919695063317899388322621,28405834049173290945023884,265453418735666220649012,2717752227338876642394,2211986739288889760,1383999383949327,653826954099,225794041,53823,9,2]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17])))))))))))))))))) by decide +kernel]
  iterate 17 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
