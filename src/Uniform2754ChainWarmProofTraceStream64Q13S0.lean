import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨64,13,1,49891345432863634314724606,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,3904739325600844413871071,9088878401254472605779700,48471423579483645936980,3731581597573099405]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [12193973883143656967305856379812881091400217522827436641,2713278262457766560619885345058689289474302818287550102,69750308835587400337946922099485760124174968147775164,478825519882341913991247269187966390795864854317817,1646085421877504331140089731335705325842092308096,3556607148488603377350929474693014645877987436,5307121533670121322977775747583052238673867,5705239973298467419748893725666980537982,4486473641856065084517321062365110559,2570740879433014324388635784410334,1048601190178801315870190935530,280177172528622394114809784,0,0]
def low0 := [0,0,0,0,0,0,0,117121981935861876344393566,3186350623607708041292476,6087995785527060210754586,0,0,0,0]
def wild1 := [11786780195298926517396135673655059945,16237058328761757447601299618878243291,9950665142976556301002933407079058220,3574028073906427337169055194833292547,834668800804702843437340673090654135,132921864868030754746027821516108789,14696637979564046088020248343268792,1119121959236026530197675711411231,56030698048103193969298718288667,1631683144395593489345633498955,19928417505276213177183764131,6752675636425371585157152,1366792931776771229664,125219207775898652]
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
