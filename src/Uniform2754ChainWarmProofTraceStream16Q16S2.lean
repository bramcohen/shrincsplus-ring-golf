import Uniform2754ChainWarmProofTraceStream16Q16S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [550099438575543391148985893720651464854748171432754,72744827063884784502191924096114660829897220319691,2284228564659387950190811637281491855277222464271,16339450355547461623524462944024931740204436163,58474565047522327670805092897340653946744839,130186243226380142919569699748640156243458,199148243673599197219048810839833082804,220834919946845195929220574771434072,182789873597440239945772478929870,109943446778429749806285187266,0,0,0,0,0,0,0]
def low2 := [196357510770936633011332858,210928999595137047016294289,216308182063521619249628070,182053264311876719743474388,120507559840766632647095016,106813027820018794621931240,75276059789627915312646942,64273253372064206911545746,25168202231031240889885519,3315038007227486979202970,0,0,0,0,0,0,0]
def wild3 := [2951595459682438202123485942106212952,1331323476151663501541220554592910357,129139480571238863661758992162255965,12958726631939632358725238675331309,1993778914825549225566242455464018,261566422799063885610403484829471,24464282067575924314984265790489,1582953620456655178426871233020,67636995286859823872210024183,1694137508427824035979392371,17999656316277244254276267,12640587688642457206992,6632121761503094347,2521380494572579,656735763171,104923798,7761]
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
