import Uniform2754ChainWarmProofTraceStream16Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [755741471866360873351463024318765980428114350084373,105040470709832053901777528206355369658100668260813,3426387908257080719909767573697846529087833992415,27430948021707795189225531691090826032089311232,111961066621848046905975749895874998247040069,288433077187197410353403663882834973909822,518089574942653219672251845542551705190,685703592444866036706624614946645004,690058604641633951052520275000425,510394151508898126830022146855,0,0,0,0,0,0,0,0,0]
def low2 := [818317457875393421065673817,726584072629227011511285699,582890438813922369617009017,568152995971260034416507311,524472433968598687379113874,326780201483626417894727501,299011318525963166118655577,170452408681411382779060080,77631520712804265581398401,23107368936667805426399304,0,0,0,0,0,0,0,0,0]
def wild3 := [16733578462483081264579980032650731743,7600365152334755243923158872558340384,754372282576880148976419246241218306,77260160875145849939243606939889417,11899688752738320072897502916019429,1560841575434575898169342467866470,146061517310166558186376586561038,9458650091492120735296688336160,404727074492366274849414292065,10179851546903807904454599028,109435604276843935755645238,101312128089735787343988,73633299966564572670,41576591497107054,17881821491876,5663998615,1246223,172,2]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18]))))))))))))))))))) by decide +kernel]
  iterate 18 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
