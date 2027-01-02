import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨64,15,1,84937601335907991607772120,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,66054726567399143005937822,4410964040384903730517105,228691340677058520240414,3028756631762745533620872,7202907582459708054802352,1696687718195054535064482,391769232121332788060,55802535794493283,3698898161229]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [14607572872301542454901062153612589987374784647514314359,3507486720378470276603212161348954649633904518737498180,97146158676067755827184092183255169943290089783916481,774022788696470749933161323671886170774161912733085,3171506899830000435800662806215893402992994142220,8347266787467311475140654802410580822419949725,15539515528495707227892045051726011432606847,21451659402869733724289294880953056812312,22473149846559987921348721495645127140,18016917378191032670690483352629647,11018600388593654163530861188771,5056946472530280629436584394,0,0,0,0]
def low0 := [84584809694651786583147839,0,0,0,165453566063299538345277014,175321795665277613935327036,7927949419803644633033004,106699333284258468298392261,34911111365484958850658502,2587781291141438480950350,0,0,0,0,0,0]
def wild1 := [110992937662345155181711245189054714664,153181671795922909006135365364777115142,94046516335458960322127820774584160584,33838076849406318821627678576138656820,7915107470938002322917434719545517669,1262283982578224149374137492639556454,139749758460771619088220930179728623,10657628639250691735072591642274371,534841985640434549576286212673583,15648644454753170502582475815071,193505941554621354690751241736,107665343349467845829331256,42982246718384828478750,11660303446358087644,1926857182478973,146509037780]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem check0L0 : List.all [0] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L1 : List.all [1] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L2 : List.all [2] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L3 : List.all [3] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L4 : List.all [4] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L5 : List.all [5] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L6 : List.all [6] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L7 : List.all [7] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L8 : List.all [8] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L9 : List.all [9] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L10 : List.all [10] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L11 : List.all [11] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L12 : List.all [12] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L13 : List.all [13] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L14 : List.all [14] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L15 : List.all [15] (part s 0 w0 cached0) = true := by decide +kernel
theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15]) by decide +kernel]
  simp only [List.all_append,check0L0,check0L1,check0L2,check0L3,check0L4,check0L5,check0L6,check0L7,check0L8,check0L9,check0L10,check0L11,check0L12,check0L13,check0L14,check0L15,Bool.and_self]
theorem fineAt0Block0 : List.map (gross (eligible w0) s.q) [0,1] = (kept0.drop 0).take 2 := by decide +kernel
theorem fineAt0Block1 : List.map (gross (eligible w0) s.q) [2,3] = (kept0.drop 2).take 2 := by decide +kernel
theorem fineAt0Block2 : List.map (gross (eligible w0) s.q) [4,5] = (kept0.drop 4).take 2 := by decide +kernel
theorem fineAt0Block3 : List.map (gross (eligible w0) s.q) [6,7] = (kept0.drop 6).take 2 := by decide +kernel
theorem fineAt0Block4 : List.map (gross (eligible w0) s.q) [8,9] = (kept0.drop 8).take 2 := by decide +kernel
theorem fineAt0Block5 : List.map (gross (eligible w0) s.q) [10,11] = (kept0.drop 10).take 2 := by decide +kernel
theorem fineAt0Block6 : List.map (gross (eligible w0) s.q) [12,13] = (kept0.drop 12).take 2 := by decide +kernel
theorem fineAt0Block7 : List.map (gross (eligible w0) s.q) [14,15] = (kept0.drop 14).take 2 := by decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15]) by decide +kernel]
  simp only [List.map_append,fineAt0Block0,fineAt0Block1,fineAt0Block2,fineAt0Block3,fineAt0Block4,fineAt0Block5,fineAt0Block6,fineAt0Block7]
  decide +kernel
theorem lowAt0Block0 : List.map (gross (reject w1 r0) s.q) [0,1] = (low0.drop 0).take 2 := by decide +kernel
theorem lowAt0Block1 : List.map (gross (reject w1 r0) s.q) [2,3] = (low0.drop 2).take 2 := by decide +kernel
theorem lowAt0Block2 : List.map (gross (reject w1 r0) s.q) [4,5] = (low0.drop 4).take 2 := by decide +kernel
theorem lowAt0Block3 : List.map (gross (reject w1 r0) s.q) [6,7] = (low0.drop 6).take 2 := by decide +kernel
theorem lowAt0Block4 : List.map (gross (reject w1 r0) s.q) [8,9] = (low0.drop 8).take 2 := by decide +kernel
theorem lowAt0Block5 : List.map (gross (reject w1 r0) s.q) [10,11] = (low0.drop 10).take 2 := by decide +kernel
theorem lowAt0Block6 : List.map (gross (reject w1 r0) s.q) [12,13] = (low0.drop 12).take 2 := by decide +kernel
theorem lowAt0Block7 : List.map (gross (reject w1 r0) s.q) [14,15] = (low0.drop 14).take 2 := by decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15]) by decide +kernel]
  simp only [List.map_append,lowAt0Block0,lowAt0Block1,lowAt0Block2,lowAt0Block3,lowAt0Block4,lowAt0Block5,lowAt0Block6,lowAt0Block7]
  decide +kernel
theorem billAt0Block0 : List.map (bill0) [0,1] = (wild1.drop 0).take 2 := by decide +kernel
theorem billAt0Block1 : List.map (bill0) [2,3] = (wild1.drop 2).take 2 := by decide +kernel
theorem billAt0Block2 : List.map (bill0) [4,5] = (wild1.drop 4).take 2 := by decide +kernel
theorem billAt0Block3 : List.map (bill0) [6,7] = (wild1.drop 6).take 2 := by decide +kernel
theorem billAt0Block4 : List.map (bill0) [8,9] = (wild1.drop 8).take 2 := by decide +kernel
theorem billAt0Block5 : List.map (bill0) [10,11] = (wild1.drop 10).take 2 := by decide +kernel
theorem billAt0Block6 : List.map (bill0) [12,13] = (wild1.drop 12).take 2 := by decide +kernel
theorem billAt0Block7 : List.map (bill0) [14,15] = (wild1.drop 14).take 2 := by decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15]) by decide +kernel]
  simp only [List.map_append,billAt0Block0,billAt0Block1,billAt0Block2,billAt0Block3,billAt0Block4,billAt0Block5,billAt0Block6,billAt0Block7]
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
