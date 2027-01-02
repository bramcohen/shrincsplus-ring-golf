import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨32,11,1,1202124279565404851607556,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,0]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [23748530146256308209890351320843427314165560581110296216,6789792780303740358439235416863858201112338249495976914,220365965129697636377077131968022253566725747772878967,2315998078276268173063272262907786003876063390204904,12435639892412829984774105397425370117548462167854,41335508141815107956047443151111305325622375713,91988351974651082697029851599230036904332996,140820866986342452351603265251979463063050,147389628485718231202596441532495575625,101250067615468587828514429891718797,41283238992466974088560155244362,7591838255748015208412137245]
def low0 := [0,0,0,0,0,0,0,0,0,0,0,0]
def wild1 := [298379891046307110403881237084194168,466609924471660713916828387552207508,325625400125334249064791248522349063,133639926636026956713348543315539824,35773765480308197086613784708087504,6539218719898426752588822495202398,827739217248125965384655825239088,71508203874446694928285667673002,3993426949505114065853655626601,126523316695437536704226777787,1615270971191100816197588316,174107834534035758725448]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem check0L0 : List.all [0,1] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L1 : List.all [2,3] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L2 : List.all [4,5] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L3 : List.all [6,7] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L4 : List.all [8,9] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L5 : List.all [10,11] (part s 0 w0 cached0) = true := by decide +kernel
theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11]) by decide +kernel]
  simp only [List.all_append,check0L0,check0L1,check0L2,check0L3,check0L4,check0L5,Bool.and_self]
theorem fineAt0Block0 : List.map (gross (eligible w0) s.q) [0,1,2,3] = (kept0.drop 0).take 4 := by decide +kernel
theorem fineAt0Block1 : List.map (gross (eligible w0) s.q) [4,5,6,7] = (kept0.drop 4).take 4 := by decide +kernel
theorem fineAt0Block2 : List.map (gross (eligible w0) s.q) [8,9,10,11] = (kept0.drop 8).take 4 := by decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,fineAt0Block0,fineAt0Block1,fineAt0Block2]
  decide +kernel
theorem lowAt0Block0 : List.map (gross (reject w1 r0) s.q) [0,1,2,3] = (low0.drop 0).take 4 := by decide +kernel
theorem lowAt0Block1 : List.map (gross (reject w1 r0) s.q) [4,5,6,7] = (low0.drop 4).take 4 := by decide +kernel
theorem lowAt0Block2 : List.map (gross (reject w1 r0) s.q) [8,9,10,11] = (low0.drop 8).take 4 := by decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,lowAt0Block0,lowAt0Block1,lowAt0Block2]
  decide +kernel
theorem billAt0Block0 : List.map (bill0) [0,1,2,3] = (wild1.drop 0).take 4 := by decide +kernel
theorem billAt0Block1 : List.map (bill0) [4,5,6,7] = (wild1.drop 4).take 4 := by decide +kernel
theorem billAt0Block2 : List.map (bill0) [8,9,10,11] = (wild1.drop 8).take 4 := by decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,billAt0Block0,billAt0Block1,billAt0Block2]
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
