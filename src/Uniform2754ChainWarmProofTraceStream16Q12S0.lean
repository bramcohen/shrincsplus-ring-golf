import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨16,12,1,590516952251468455727555,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,0,0]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [69977942726537027740121318901520178948728557910536712682,28464389708050319053691473026907511884819218867596801517,1380977466482090278464102659993266102147028853494742815,28100700870750069933260366680481074432169334270489529,320285331893011967232348018136273953445413795064532,2363007922652692004600162161877549237764080787199,12069351137624238398135923123519208944810532857,43905793563886354891734782543387731357301682,114176045308093005073988211365797138065592,208341533718480498083404372484929639783,254226877312723655846771920772645384,186739963448938187216703474838970,62550889244697850990021357848]
def low0 := [0,0,0,0,0,0,0,0,0,0,0,0,0]
def wild1 := [2732978482180646990509206780555068337,4129689674796748738715624950373138299,2775554561673885652451105624208496106,1093639110570041828505193553858621353,279802086653280888496141512370376127,48532918941643781352318392732058989,5766239740611546748402890028265791,460917464578668644251281866426653,23468360753323512089401678176350,672431956913863035317517294488,7867454801652352657945178295,1416785850634961030613791,115263244872112415272]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem check0L0 : List.all [0,1] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L1 : List.all [2,3] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L2 : List.all [4,5] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L3 : List.all [6,7] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L4 : List.all [8,9] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L5 : List.all [10,11] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L6 : List.all [12] (part s 0 w0 cached0) = true := by decide +kernel
theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12]) by decide +kernel]
  simp only [List.all_append,check0L0,check0L1,check0L2,check0L3,check0L4,check0L5,check0L6,Bool.and_self]
theorem fineAt0Block0 : List.map (gross (eligible w0) s.q) [0,1,2,3] = (kept0.drop 0).take 4 := by decide +kernel
theorem fineAt0Block1 : List.map (gross (eligible w0) s.q) [4,5,6,7] = (kept0.drop 4).take 4 := by decide +kernel
theorem fineAt0Block2 : List.map (gross (eligible w0) s.q) [8,9,10,11] = (kept0.drop 8).take 4 := by decide +kernel
theorem fineAt0Block3 : List.map (gross (eligible w0) s.q) [12] = (kept0.drop 12).take 1 := by decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,fineAt0Block0,fineAt0Block1,fineAt0Block2,fineAt0Block3]
  decide +kernel
theorem lowAt0Block0 : List.map (gross (reject w1 r0) s.q) [0,1,2,3] = (low0.drop 0).take 4 := by decide +kernel
theorem lowAt0Block1 : List.map (gross (reject w1 r0) s.q) [4,5,6,7] = (low0.drop 4).take 4 := by decide +kernel
theorem lowAt0Block2 : List.map (gross (reject w1 r0) s.q) [8,9,10,11] = (low0.drop 8).take 4 := by decide +kernel
theorem lowAt0Block3 : List.map (gross (reject w1 r0) s.q) [12] = (low0.drop 12).take 1 := by decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,lowAt0Block0,lowAt0Block1,lowAt0Block2,lowAt0Block3]
  decide +kernel
theorem billAt0Block0 : List.map (bill0) [0,1,2,3] = (wild1.drop 0).take 4 := by decide +kernel
theorem billAt0Block1 : List.map (bill0) [4,5,6,7] = (wild1.drop 4).take 4 := by decide +kernel
theorem billAt0Block2 : List.map (bill0) [8,9,10,11] = (wild1.drop 8).take 4 := by decide +kernel
theorem billAt0Block3 : List.map (bill0) [12] = (wild1.drop 12).take 1 := by decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,billAt0Block0,billAt0Block1,billAt0Block2,billAt0Block3]
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
