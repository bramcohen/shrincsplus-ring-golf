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

theorem check4L0 : List.all [0,1] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L1 : List.all [2,3] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L2 : List.all [4,5] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L3 : List.all [6,7] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L4 : List.all [8,9] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L5 : List.all [10,11] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L6 : List.all [12,13] (part s 4 w4 cached4) = true := by decide +kernel
theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check4L0,check4L1,check4L2,check4L3,check4L4,check4L5,check4L6,Bool.and_self]
theorem fineAt4Block0 : List.map (gross (eligible w4) s.q) [0,1,2,3] = (kept4.drop 0).take 4 := by decide +kernel
theorem fineAt4Block1 : List.map (gross (eligible w4) s.q) [4,5,6,7] = (kept4.drop 4).take 4 := by decide +kernel
theorem fineAt4Block2 : List.map (gross (eligible w4) s.q) [8,9,10,11] = (kept4.drop 8).take 4 := by decide +kernel
theorem fineAt4Block3 : List.map (gross (eligible w4) s.q) [12,13] = (kept4.drop 12).take 2 := by decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt4Block0,fineAt4Block1,fineAt4Block2,fineAt4Block3]
  decide +kernel
theorem lowAt4Block0 : List.map (gross (reject w5 r4) s.q) [0,1,2,3] = (low4.drop 0).take 4 := by decide +kernel
theorem lowAt4Block1 : List.map (gross (reject w5 r4) s.q) [4,5,6,7] = (low4.drop 4).take 4 := by decide +kernel
theorem lowAt4Block2 : List.map (gross (reject w5 r4) s.q) [8,9,10,11] = (low4.drop 8).take 4 := by decide +kernel
theorem lowAt4Block3 : List.map (gross (reject w5 r4) s.q) [12,13] = (low4.drop 12).take 2 := by decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt4Block0,lowAt4Block1,lowAt4Block2,lowAt4Block3]
  decide +kernel
theorem billAt4Block0 : List.map (bill4) [0,1,2,3] = (wild5.drop 0).take 4 := by decide +kernel
theorem billAt4Block1 : List.map (bill4) [4,5,6,7] = (wild5.drop 4).take 4 := by decide +kernel
theorem billAt4Block2 : List.map (bill4) [8,9,10,11] = (wild5.drop 8).take 4 := by decide +kernel
theorem billAt4Block3 : List.map (bill4) [12,13] = (wild5.drop 12).take 2 := by decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt4Block0,billAt4Block1,billAt4Block2,billAt4Block3]
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
