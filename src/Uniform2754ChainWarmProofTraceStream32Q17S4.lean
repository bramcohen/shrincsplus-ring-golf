import Uniform2754ChainWarmProofTraceStream32Q17S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [153430218552265909234829118369942171104633770,21486963107505132945816496148639436958421842,693365873270577961760477019686658352527164,5133220595182191645505112053919294591711,19063829717082713375267797025196778713,44225192510319920809947786346415818,70889656798566599299260358884169,82908638036347328142036500763,63048093904660564947016525,0,0,0,0,0,0,0,0,0]
def low4 := [579634526613256155354627737,589718910419580118946641778,402269539496076725318065322,395107906945367060502485638,252045221001037877637459710,202752003645942634999367193,76317519891570453743772059,14887997133547067850165269,78205062792922230316398,50575613716058583748,0,0,0,0,0,0,0,0]
def wild5 := [28861576098329741083556195841704,6497533919559172338762649613442,328431344621721545176426597447,12140506154135748860692361443,1516397309026105324195423825,364721955020061747465687975,91458735149724945998337621,15868377666634487206680681,120132494517968383609304,1101542195696089336702,11260526160959824499,9163683898072630,5732674278415,2707781256,934952,224,2,2]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17])))))))))))))))))) by decide +kernel]
  iterate 17 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
