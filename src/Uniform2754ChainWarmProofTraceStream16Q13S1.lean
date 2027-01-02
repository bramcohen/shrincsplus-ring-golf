import Uniform2754ChainWarmProofTraceStream16Q13S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [281638087670038645412270947027968152484164089700190999,45385724304431365747580019192564750815695753040049386,1205796742207815915925199842503482663134797583964015,5895762391166090393079123018713941150105377934603,13634988250271031645555063312367103201521603231,18862256274093506487110880766096897425553082,17278531793800595987824780086299878742924,11017652694967586601033107984062141243,4996982640383189044593080786712859,1578460984796972621359882147313,0,0,0,0]
def low1 := [0,0,0,743533896442544366754901,0,900244554295912575421410,2847447990597048387916636,3066324648561314533755012,3369143689052917323680550,1064911110811007220243079,0,0,0,0]
def wild2 := [2857157695039637148693415004069333997,2572535754611969946876029266052440908,1100796161057987179590528662209492658,322328354011222507890245111779794117,63421722760673268501859354523763138,8555852540978271175604497910758608,802861559713491879117248859227850,51991769086329790792715656585144,2220880485778768883673122434940,55387383470790795160847591769,579821477761111823599324397,206244417316841527378264,43782026422287169419,4203590529750679]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem check1L0 : List.all [0,1] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L1 : List.all [2,3] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L2 : List.all [4,5] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L3 : List.all [6,7] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L4 : List.all [8,9] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L5 : List.all [10,11] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L6 : List.all [12,13] (part s 1 w1 cached1) = true := by decide +kernel
theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check1L0,check1L1,check1L2,check1L3,check1L4,check1L5,check1L6,Bool.and_self]
theorem fineAt1Block0 : List.map (gross (eligible w1) s.q) [0,1,2,3] = (kept1.drop 0).take 4 := by decide +kernel
theorem fineAt1Block1 : List.map (gross (eligible w1) s.q) [4,5,6,7] = (kept1.drop 4).take 4 := by decide +kernel
theorem fineAt1Block2 : List.map (gross (eligible w1) s.q) [8,9,10,11] = (kept1.drop 8).take 4 := by decide +kernel
theorem fineAt1Block3 : List.map (gross (eligible w1) s.q) [12,13] = (kept1.drop 12).take 2 := by decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt1Block0,fineAt1Block1,fineAt1Block2,fineAt1Block3]
  decide +kernel
theorem lowAt1Block0 : List.map (gross (reject w2 r1) s.q) [0,1,2,3] = (low1.drop 0).take 4 := by decide +kernel
theorem lowAt1Block1 : List.map (gross (reject w2 r1) s.q) [4,5,6,7] = (low1.drop 4).take 4 := by decide +kernel
theorem lowAt1Block2 : List.map (gross (reject w2 r1) s.q) [8,9,10,11] = (low1.drop 8).take 4 := by decide +kernel
theorem lowAt1Block3 : List.map (gross (reject w2 r1) s.q) [12,13] = (low1.drop 12).take 2 := by decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt1Block0,lowAt1Block1,lowAt1Block2,lowAt1Block3]
  decide +kernel
theorem billAt1Block0 : List.map (bill1) [0,1,2,3] = (wild2.drop 0).take 4 := by decide +kernel
theorem billAt1Block1 : List.map (bill1) [4,5,6,7] = (wild2.drop 4).take 4 := by decide +kernel
theorem billAt1Block2 : List.map (bill1) [8,9,10,11] = (wild2.drop 8).take 4 := by decide +kernel
theorem billAt1Block3 : List.map (bill1) [12,13] = (wild2.drop 12).take 2 := by decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt1Block0,billAt1Block1,billAt1Block2,billAt1Block3]
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
