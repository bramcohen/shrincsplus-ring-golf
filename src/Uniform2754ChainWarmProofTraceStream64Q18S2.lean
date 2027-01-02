import Uniform2754ChainWarmProofTraceStream64Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [44385188498210906578460414840948859477796585130332,5957417149848319434249361509564860496676425227280,189601617402806417213800449264160063607521351188,1439923581101213942025248025653108626887309228,5551039036550129919230952366482624138574765,13485874255361533786449840432782234497899,22827197072323233939151390574873883836,28460607540961979895216691899123572,26977325726762487281230774218993,18485642935326684908070631618,0,0,0,0,0,0,0,0,0]
def low2 := [25676122834447757272920193259,24666783709064810545713275527,25285829741997181476419156759,25467297333986701174537969733,13383805804419567502260485094,14641679046784478485887292931,7040866754173031058467581823,5386881774070395295513101059,1912677754720812769456449995,25616286344334184927443345,0,0,0,0,0,0,0,0,0]
def wild3 := [1622597305225779089544325503827270472,594045215348708778454300240170248253,50180114860695697079390500863482008,4395209527717304682837455813151393,653331974554965199446506417638569,85516428851948131753758975368792,8009889789153832779272142734083,523796499500648677826867084968,24100484152105231020326506233,582821065794428697600645023,6004563404750963197217697,5545231864159236842884,4020421077629041305,2264580635795418,971615126596,307008756,67386,11,2]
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
