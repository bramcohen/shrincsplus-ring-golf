import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨16,17,1,4400205352908925007059617,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,151735980790602288938746,539054734505718446971784,267504991275339731608,62378798637806325]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [116928484510377256037774807073713241704650703981480794651,55001702853560361976930000053750268821443905508827183959,3360089490802496954414709809399238691790807171733616828,95587453960380427870443014838114069082010164732422151,1635782944922939718217532383482106383959000520592034,19220059735038679522524830181044598650053061530441,166177855846070246816527968216231881536800137758,1098908245949622352924443736154013168798184682,5680940607767063093824307833744108519170749,23219660374518950197186795980057896338589,75296353883819255811106296151328790106,193052592879192298235585532189777552,387139207257230846465174449459406,595110205138571566689196881490,677555080606880893829117794,0,0,0]
def low0 := [0,0,0,0,0,0,0,0,2644414407641963848300361,1680304369027674950701470,0,0,0,0,0,0,0,0]
def wild1 := [570104060140475911462210586191070101296,856054080309737473310714481430455654132,573668800591801639117796730244873647736,226072639696801419035535040218522226088,58018556542829523769720350773684969230,10121694131806556250897384446627084827,1212440399060448396369151932044387993,97936230548418752977198307112240263,5051742454017061826978595670021115,147185737557727490356165792270886,1774099422258082533986882071276,1048804661191393929072104680,478331984319831577633562,165337161529592492942,41943342218799164,7375358987154,804162585,41006]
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
theorem check0L16 : List.all [16] (part s 0 w0 cached0) = true := by decide +kernel
theorem check0L17 : List.all [17] (part s 0 w0 cached0) = true := by decide +kernel
theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16] ++ [17]) by decide +kernel]
  simp only [List.all_append,check0L0,check0L1,check0L2,check0L3,check0L4,check0L5,check0L6,check0L7,check0L8,check0L9,check0L10,check0L11,check0L12,check0L13,check0L14,check0L15,check0L16,check0L17,Bool.and_self]
theorem fineAt0Block0 : List.map (gross (eligible w0) s.q) [0,1] = (kept0.drop 0).take 2 := by decide +kernel
theorem fineAt0Block1 : List.map (gross (eligible w0) s.q) [2,3] = (kept0.drop 2).take 2 := by decide +kernel
theorem fineAt0Block2 : List.map (gross (eligible w0) s.q) [4,5] = (kept0.drop 4).take 2 := by decide +kernel
theorem fineAt0Block3 : List.map (gross (eligible w0) s.q) [6,7] = (kept0.drop 6).take 2 := by decide +kernel
theorem fineAt0Block4 : List.map (gross (eligible w0) s.q) [8,9] = (kept0.drop 8).take 2 := by decide +kernel
theorem fineAt0Block5 : List.map (gross (eligible w0) s.q) [10,11] = (kept0.drop 10).take 2 := by decide +kernel
theorem fineAt0Block6 : List.map (gross (eligible w0) s.q) [12,13] = (kept0.drop 12).take 2 := by decide +kernel
theorem fineAt0Block7 : List.map (gross (eligible w0) s.q) [14,15] = (kept0.drop 14).take 2 := by decide +kernel
theorem fineAt0Block8 : List.map (gross (eligible w0) s.q) [16,17] = (kept0.drop 16).take 2 := by decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17]) by decide +kernel]
  simp only [List.map_append,fineAt0Block0,fineAt0Block1,fineAt0Block2,fineAt0Block3,fineAt0Block4,fineAt0Block5,fineAt0Block6,fineAt0Block7,fineAt0Block8]
  decide +kernel
theorem lowAt0Block0 : List.map (gross (reject w1 r0) s.q) [0,1] = (low0.drop 0).take 2 := by decide +kernel
theorem lowAt0Block1 : List.map (gross (reject w1 r0) s.q) [2,3] = (low0.drop 2).take 2 := by decide +kernel
theorem lowAt0Block2 : List.map (gross (reject w1 r0) s.q) [4,5] = (low0.drop 4).take 2 := by decide +kernel
theorem lowAt0Block3 : List.map (gross (reject w1 r0) s.q) [6,7] = (low0.drop 6).take 2 := by decide +kernel
theorem lowAt0Block4 : List.map (gross (reject w1 r0) s.q) [8,9] = (low0.drop 8).take 2 := by decide +kernel
theorem lowAt0Block5 : List.map (gross (reject w1 r0) s.q) [10,11] = (low0.drop 10).take 2 := by decide +kernel
theorem lowAt0Block6 : List.map (gross (reject w1 r0) s.q) [12,13] = (low0.drop 12).take 2 := by decide +kernel
theorem lowAt0Block7 : List.map (gross (reject w1 r0) s.q) [14,15] = (low0.drop 14).take 2 := by decide +kernel
theorem lowAt0Block8 : List.map (gross (reject w1 r0) s.q) [16,17] = (low0.drop 16).take 2 := by decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17]) by decide +kernel]
  simp only [List.map_append,lowAt0Block0,lowAt0Block1,lowAt0Block2,lowAt0Block3,lowAt0Block4,lowAt0Block5,lowAt0Block6,lowAt0Block7,lowAt0Block8]
  decide +kernel
theorem billAt0Block0 : List.map (bill0) [0,1] = (wild1.drop 0).take 2 := by decide +kernel
theorem billAt0Block1 : List.map (bill0) [2,3] = (wild1.drop 2).take 2 := by decide +kernel
theorem billAt0Block2 : List.map (bill0) [4,5] = (wild1.drop 4).take 2 := by decide +kernel
theorem billAt0Block3 : List.map (bill0) [6,7] = (wild1.drop 6).take 2 := by decide +kernel
theorem billAt0Block4 : List.map (bill0) [8,9] = (wild1.drop 8).take 2 := by decide +kernel
theorem billAt0Block5 : List.map (bill0) [10,11] = (wild1.drop 10).take 2 := by decide +kernel
theorem billAt0Block6 : List.map (bill0) [12,13] = (wild1.drop 12).take 2 := by decide +kernel
theorem billAt0Block7 : List.map (bill0) [14,15] = (wild1.drop 14).take 2 := by decide +kernel
theorem billAt0Block8 : List.map (bill0) [16,17] = (wild1.drop 16).take 2 := by decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17]) by decide +kernel]
  simp only [List.map_append,billAt0Block0,billAt0Block1,billAt0Block2,billAt0Block3,billAt0Block4,billAt0Block5,billAt0Block6,billAt0Block7,billAt0Block8]
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
