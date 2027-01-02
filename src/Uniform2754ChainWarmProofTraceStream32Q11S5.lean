import Uniform2754ChainWarmProofTraceStream32Q11S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [25014671676401290586136748348864128263713,2998481365767512743825975633905751731296,86011307724677265770281448006040321089,414502858215652075914811020776648365,923638270163157890301770702801688,1196677175176971165762048727509,982460455270014929230695383,0,0,0,0,0]
def low5 := [73744477066031715644100155,74304462105020797693975300,55003659988800966164329438,33383257420257773551427398,19452519788453071294366702,8628277808501309264407134,821747410416060418679204,448838206948176786498,162202372907268516,36960955327463,0,0]
def wild6 := [106966327860139660812509241,86053512983945605166024591,56188846465315150364175744,33450862904576763238015667,19455161814994051428592664,8628369124548217980633645,821751840069892858871476,449087375743396150304,172637070906289088,295073602969968,2662400097005,324570368]
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6

theorem check5L0 : List.all [0,1] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L1 : List.all [2,3] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L2 : List.all [4,5] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L3 : List.all [6,7] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L4 : List.all [8,9] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L5 : List.all [10,11] (part s 5 w5 cached5) = true := by decide +kernel
theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11]) by decide +kernel]
  simp only [List.all_append,check5L0,check5L1,check5L2,check5L3,check5L4,check5L5,Bool.and_self]
theorem fineAt5Block0 : List.map (gross (eligible w5) s.q) [0,1,2,3] = (kept5.drop 0).take 4 := by decide +kernel
theorem fineAt5Block1 : List.map (gross (eligible w5) s.q) [4,5,6,7] = (kept5.drop 4).take 4 := by decide +kernel
theorem fineAt5Block2 : List.map (gross (eligible w5) s.q) [8,9,10,11] = (kept5.drop 8).take 4 := by decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,fineAt5Block0,fineAt5Block1,fineAt5Block2]
  decide +kernel
theorem lowAt5Block0 : List.map (gross (reject w6 r5) s.q) [0,1,2,3] = (low5.drop 0).take 4 := by decide +kernel
theorem lowAt5Block1 : List.map (gross (reject w6 r5) s.q) [4,5,6,7] = (low5.drop 4).take 4 := by decide +kernel
theorem lowAt5Block2 : List.map (gross (reject w6 r5) s.q) [8,9,10,11] = (low5.drop 8).take 4 := by decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,lowAt5Block0,lowAt5Block1,lowAt5Block2]
  decide +kernel
theorem billAt5Block0 : List.map (bill5) [0,1,2,3] = (wild6.drop 0).take 4 := by decide +kernel
theorem billAt5Block1 : List.map (bill5) [4,5,6,7] = (wild6.drop 4).take 4 := by decide +kernel
theorem billAt5Block2 : List.map (bill5) [8,9,10,11] = (wild6.drop 8).take 4 := by decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,billAt5Block0,billAt5Block1,billAt5Block2]
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
