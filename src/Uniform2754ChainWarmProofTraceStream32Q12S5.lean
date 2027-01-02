import Uniform2754ChainWarmProofTraceStream32Q12S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [35676545044332005026584803989710920754179,4403234531378776914520363169355831742034,129099883026135895569812611278279816606,681057201051066652330142599188769727,1692607418223084500564567695089292,2490445179042728030481416632827,2379215537267659440880834234,0,0,0,0,0,0]
def low5 := [62506293502346363085085709,64465950032456313114185517,58366886002654858179975336,43922389773512804551154543,28259075300936567140607149,7947737617345727865798002,2071477279101355587186385,1351817667220135314055,608256790731191607,183003928156352,0,0,0]
def wild6 := [208408010197023075481929352,99202186904263605239713742,60807909920785620432494057,44040564632692091391856804,28264926893757099193777075,7948103717301743394274800,2071504548361349063264718,1353507877355502312939,679828613825298747,1958539046442974,18437759265224,4448805571,480093]
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6

theorem check5L0 : List.all [0,1] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L1 : List.all [2,3] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L2 : List.all [4,5] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L3 : List.all [6,7] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L4 : List.all [8,9] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L5 : List.all [10,11] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L6 : List.all [12] (part s 5 w5 cached5) = true := by decide +kernel
theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12]) by decide +kernel]
  simp only [List.all_append,check5L0,check5L1,check5L2,check5L3,check5L4,check5L5,check5L6,Bool.and_self]
theorem fineAt5Block0 : List.map (gross (eligible w5) s.q) [0,1,2,3] = (kept5.drop 0).take 4 := by decide +kernel
theorem fineAt5Block1 : List.map (gross (eligible w5) s.q) [4,5,6,7] = (kept5.drop 4).take 4 := by decide +kernel
theorem fineAt5Block2 : List.map (gross (eligible w5) s.q) [8,9,10,11] = (kept5.drop 8).take 4 := by decide +kernel
theorem fineAt5Block3 : List.map (gross (eligible w5) s.q) [12] = (kept5.drop 12).take 1 := by decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,fineAt5Block0,fineAt5Block1,fineAt5Block2,fineAt5Block3]
  decide +kernel
theorem lowAt5Block0 : List.map (gross (reject w6 r5) s.q) [0,1,2,3] = (low5.drop 0).take 4 := by decide +kernel
theorem lowAt5Block1 : List.map (gross (reject w6 r5) s.q) [4,5,6,7] = (low5.drop 4).take 4 := by decide +kernel
theorem lowAt5Block2 : List.map (gross (reject w6 r5) s.q) [8,9,10,11] = (low5.drop 8).take 4 := by decide +kernel
theorem lowAt5Block3 : List.map (gross (reject w6 r5) s.q) [12] = (low5.drop 12).take 1 := by decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,lowAt5Block0,lowAt5Block1,lowAt5Block2,lowAt5Block3]
  decide +kernel
theorem billAt5Block0 : List.map (bill5) [0,1,2,3] = (wild6.drop 0).take 4 := by decide +kernel
theorem billAt5Block1 : List.map (bill5) [4,5,6,7] = (wild6.drop 4).take 4 := by decide +kernel
theorem billAt5Block2 : List.map (bill5) [8,9,10,11] = (wild6.drop 8).take 4 := by decide +kernel
theorem billAt5Block3 : List.map (bill5) [12] = (wild6.drop 12).take 1 := by decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,billAt5Block0,billAt5Block1,billAt5Block2,billAt5Block3]
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
