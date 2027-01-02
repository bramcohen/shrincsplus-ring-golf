import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨32,13,1,1550109641706555465193274,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,0,0,30569116447318830320511]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [29813290946970465762911002767058248772698049637061823060,9293994590600798310919186546541455926137271599568076726,330814989966439509296488619605167982843745279494177587,4130884818104264456516786082760527327849768142396159,27404524330213172871945428368423191026617666698377,116417316851532994144425179061280933407600376160,344213968674913692087493934464385998934453025,736030236801567973747577350604366109843475,1153715579434332148186218147314089170027,1319397750030679297605217549434612445,1074994213706631288765087527364792,592660173265148899687886679297,198552130434547980916545852,0]
def low0 := [0,0,0,0,0,0,0,0,0,843775096342169819666479,0,0,0,0]
def wild1 := [6269966757328188321202009576280718515,9860226778569012160462567146435708346,6918598172801639546109160066731954824,2854468109104799504983450392842697382,768017356083255740535420184276070234,141095346327782650748615341237033071,17951769421839657866975977336275892,1559527096992610060077457571863035,87668707330381829117282707381233,2801329384753757982367253447453,36280904103234971450835351287,11446141385895986956067428,2158204023226555155957,184296438395456956]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem check0L0 : List.all [0,1] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L1 : List.all [2,3] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L2 : List.all [4,5] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L3 : List.all [6,7] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L4 : List.all [8,9] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L5 : List.all [10,11] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L6 : List.all [12,13] (part s 0 w0 cached0) = true := by decide +kernel
theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check0L0,check0L1,check0L2,check0L3,check0L4,check0L5,check0L6,Bool.and_self]
theorem fineAt0Block0 : List.map (gross (eligible w0) s.q) [0,1,2,3] = (kept0.drop 0).take 4 := by decide +kernel
theorem fineAt0Block1 : List.map (gross (eligible w0) s.q) [4,5,6,7] = (kept0.drop 4).take 4 := by decide +kernel
theorem fineAt0Block2 : List.map (gross (eligible w0) s.q) [8,9,10,11] = (kept0.drop 8).take 4 := by decide +kernel
theorem fineAt0Block3 : List.map (gross (eligible w0) s.q) [12,13] = (kept0.drop 12).take 2 := by decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt0Block0,fineAt0Block1,fineAt0Block2,fineAt0Block3]
  decide +kernel
theorem lowAt0Block0 : List.map (gross (reject w1 r0) s.q) [0,1,2,3] = (low0.drop 0).take 4 := by decide +kernel
theorem lowAt0Block1 : List.map (gross (reject w1 r0) s.q) [4,5,6,7] = (low0.drop 4).take 4 := by decide +kernel
theorem lowAt0Block2 : List.map (gross (reject w1 r0) s.q) [8,9,10,11] = (low0.drop 8).take 4 := by decide +kernel
theorem lowAt0Block3 : List.map (gross (reject w1 r0) s.q) [12,13] = (low0.drop 12).take 2 := by decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt0Block0,lowAt0Block1,lowAt0Block2,lowAt0Block3]
  decide +kernel
theorem billAt0Block0 : List.map (bill0) [0,1,2,3] = (wild1.drop 0).take 4 := by decide +kernel
theorem billAt0Block1 : List.map (bill0) [4,5,6,7] = (wild1.drop 4).take 4 := by decide +kernel
theorem billAt0Block2 : List.map (bill0) [8,9,10,11] = (wild1.drop 8).take 4 := by decide +kernel
theorem billAt0Block3 : List.map (bill0) [12,13] = (wild1.drop 12).take 2 := by decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt0Block0,billAt0Block1,billAt0Block2,billAt0Block3]
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
