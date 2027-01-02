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

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
