import Uniform2754ChainWarmProofTraceStream32Q17S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [146729802932188178459299099584198047131188566001999,19467628917703536411274379203135753863520497072353,613692668536708799258989454949241762210342429430,4498549021730904250932947176516309886314850544,16613842528701795643292309640735550511466783,38424337495224189521518411320023906793646,61510538434837006861933425800530707407,71993910196581402473895249537029286,63533605849550686734940181293373,41060374430551328920994307438,0,0,0,0,0,0,0,0]
def low2 := [502032476806696362452101632,539941308324665531972943203,539178167295113678943197180,376635292751516073221033318,332168260944618014134333583,278113816816002611298788284,194161099171570066971490936,119447378304315103614987125,71495524961786377938058671,2972018390703620534248988,0,0,0,0,0,0,0,0]
def wild3 := [1787534885421290702163151847384124655,774069855965405640018606142786927185,73485475055014793874358437018743268,7188250055654944294117744916614251,1095960058889663709394912518839408,143678085689940051432970222476959,13444529688663760342491479024772,870576539319122706917255183301,37293241459800247943958704317,935876985360293469165458150,9992962227246315959097527,8125930751310963983107,5079817821327427403,2397784907099460,827383788404,197066059,28976,3]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17])))))))))))))))))) by decide +kernel]
  iterate 17 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
