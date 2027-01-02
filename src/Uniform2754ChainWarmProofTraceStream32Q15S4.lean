import Uniform2754ChainWarmProofTraceStream32Q15S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [94526533326846998879398898528788786149991316,12623110986766036113192545638967498387097171,392781745718456244117501484935220689124154,2579834126598511865935890925807574817375,8323990622822987816763974496753855006,16500731616425803010667921177851190,22215570818972933947037399995344,21384741803363320003793942292,9408241362376497962309120,0,0,0,0,0,0,0]
def low4 := [186968550091679337085851177,187759169480412035830859062,211836200711013631579010776,145924450967816516170060929,109345984338094884237602908,66047028202571280249295482,38483459824956863784338152,2753078060279996360904632,15124241721151180643970,7741884103269025800,0,0,0,0,0,0]
def wild5 := [3838083753595583788859483040437,831483954028297843621011413406,40728807202931132043041125793,1555196513220689652561365069,264708522209657210467087408,86030838548152801055171991,40350942386679142566473795,2873891383708120167307370,20282666537324108450307,136561017510137856361,1363522041716245685,802554643357939,338626578833,97016651,16922,3]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15])))))))))))))))) by decide +kernel]
  iterate 15 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
