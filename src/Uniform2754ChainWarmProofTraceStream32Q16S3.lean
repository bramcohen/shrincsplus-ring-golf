import Uniform2754ChainWarmProofTraceStream32Q16S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [119693710960359171245422029546164936392478939775,16381211709057357338003660132370118873271378470,520624753897501140208784930572653575590477414,3721261920680924172615239061273839362902533,13250338055260312267541871539695395544428,29277668022185682015897001256199335561,44371781166340860849323704567053275,48684607713682818749941986421502,39797101606581140917664897911,16289567220825786694368501,0,0,0,0,0,0,0]
def low3 := [365083951257441878936650004,393094264186848894545246213,283391322597515041887032027,225372947333056782512104536,210663209208876978969780226,129908994503583433538941911,95297145917522377010432917,53718016612984871813972547,4127649761024092114657050,19873843641125851639885,0,0,0,0,0,0,0]
def wild4 := [3944945239054393216453443403580975,1052386946213237160839706586448332,63326533271011744783203216068731,3467218162791553282532801739031,457490911912521889802409866431,59558225169022185676917363561,5651648247136808734111216924,413263737896993506069876688,19487650652626069882506340,404053625855444191145568,4090600480286161037375,2873114800492502367,1507603627082315,573204643899,149309537,23857,3]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16]))))))))))))))))) by decide +kernel]
  iterate 16 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
