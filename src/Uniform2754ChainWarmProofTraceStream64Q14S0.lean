import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨64,14,1,62889912767650867644102414,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,6157989426420701842724969,54016692627292700299945865,63115850034368984106472995,339319991561672448990914,52239186075250042468,3720756799609921]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [13383792057937921579214512270254369077360915755868522247,3098104488163094496181394520573925186793945595848999861,82789423644969054567849816710871078619512731313265985,614337281316863434774819121560828031847647282181839,2315196240358061265891046654625276489138547330554,5548757103208035349299694470944067004978220208,9305691973088116070832050008743282601686354,11425783796172679368023308423632099696242,10478028967462058532731528807211765913,7202463081689324706221730060585414,3671456964898551876767701015588,1287063886303359122964907446,0,0,0]
def low0 := [0,0,0,0,0,0,178189607686165753442540888,7209370183421678745271113,44043663077883057980919697,42125350143025129425469872,0,0,0,0,0]
def wild1 := [38868123998254741458927766884726526926,53595837490801593729876095437426471255,32877263222820091552640305708428890852,11819584204787505508014064785973106661,2762646100120576269246092077573436705,440284046841118943612379719203311740,48714153933980103034902953383581285,3712397770093227585317577493977429,186093233825276597264499490763628,5432395824473438339477235624914,66766532937149387977438509550,29928084299316830232572572,9019895754139049577242,1641355887012443995,136404289327024]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14]))))))))))))))) by decide +kernel]
  iterate 14 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
