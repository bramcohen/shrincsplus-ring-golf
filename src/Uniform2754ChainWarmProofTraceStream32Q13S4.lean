import Uniform2754ChainWarmProofTraceStream32Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [55290888237804147792639683720555444654160853,7008831310105039513998692923178314714245743,209677641291555016771492389761243788996039,1195681844332273524878132128781278806334,3263023920863425033466712110357034783,5349745649614966439691322726869608,5812284380117157306507840618483,4379174920805380871311703527,1657096269895330956629118,0,0,0,0,0]
def low4 := [121052352430242777949462353,107886014874213921528172032,82400843899854754285580139,69832448955182377012385743,45318633830075939226538712,28135646788473360076204170,13359390705483267910780668,1446963711742840875108645,2168455149999427263640,807517095395403659,0,0,0,0]
def wild5 := [321379651156124917501139124682,66821299781339435901993960945,3216019074714758220105100320,175432970711203014426028830,57231791346438115870169460,29672593674486164778204683,13502928519627630219903000,1456240407464584899154835,2563853281818103145134,10642691500234967619,102804038593461654,36864879814553,7888423763,763373]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
