import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨64,18,16,303546076560533031818327804,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [4190361197087091102331562,6199280137439111536932053,3656108700724207378580872,1328400203555031988670654,336405510540427970615731,54933055370966012075449037,7367022837301800581916775,258447432100049441687717840,19428429411528998418924006,179153061288648383730336004,7160253537385391941324401,14360184868878365284426162,69232617462309569783279212,31961130510555309891219,11377945955802158101,3016058259387410,560901239438,65332019,3589]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [18478781616922615598026449022040042304887797644149465315,4881700366946211036466472426692876263715844412525287649,148535796896058047513195652341203829697299784781783653,1420405293543213767711143290958478730269904585020545,7204907796001758388001762543916696704319088361957,24018231464289696679622048307524837239729400651,57963866380692089871187410915762166732721157,106497183124931493039912366243830414263452,153217241387336973366702706104818561444,175322878929754148248089817335757487,160725335605542476417580454922795,118114993824685138454168938221,0,0,0,0,0,0,0]
def low0 := [530747948916376208391028404,629821964688244967454019723,1689601138424242216795583495,315883976298345028887993804,605047003650130795730675509,730416070646199458930109494,310727079963391399396500115,194575386305453863709138703,382405366819017063944246788,203386390417660815952545490,0,0,0,0,0,0,0,0,0]
def wild1 := [1455617169234922277137728181251192709025,2013218392224380123464925216414396930073,1238682008083982549084934799953276112741,446607518849938357935292025952007817794,104668588501266222425739025455665647860,16721415308366410533318583635802099693,1854296580435677632002772637706753443,141682088323913599761220655519673055,7131943080041785659664387871798657,210001998155596022034089978076286,2642493307618974065130447564249,2312068938330582862644730975,1589361211328696466927566,849322364186734138801,345885751279585565,103783634571079,21639461602,2801529,171]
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
theorem check0L18 : List.all [18] (part s 0 w0 cached0) = true := by decide +kernel
theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16] ++ [17] ++ [18]) by decide +kernel]
  simp only [List.all_append,check0L0,check0L1,check0L2,check0L3,check0L4,check0L5,check0L6,check0L7,check0L8,check0L9,check0L10,check0L11,check0L12,check0L13,check0L14,check0L15,check0L16,check0L17,check0L18,Bool.and_self]
theorem fineAt0Block0 : List.map (gross (eligible w0) s.q) [0,1] = (kept0.drop 0).take 2 := by decide +kernel
theorem fineAt0Block1 : List.map (gross (eligible w0) s.q) [2,3] = (kept0.drop 2).take 2 := by decide +kernel
theorem fineAt0Block2 : List.map (gross (eligible w0) s.q) [4,5] = (kept0.drop 4).take 2 := by decide +kernel
theorem fineAt0Block3 : List.map (gross (eligible w0) s.q) [6,7] = (kept0.drop 6).take 2 := by decide +kernel
theorem fineAt0Block4 : List.map (gross (eligible w0) s.q) [8,9] = (kept0.drop 8).take 2 := by decide +kernel
theorem fineAt0Block5 : List.map (gross (eligible w0) s.q) [10,11] = (kept0.drop 10).take 2 := by decide +kernel
theorem fineAt0Block6 : List.map (gross (eligible w0) s.q) [12,13] = (kept0.drop 12).take 2 := by decide +kernel
theorem fineAt0Block7 : List.map (gross (eligible w0) s.q) [14,15] = (kept0.drop 14).take 2 := by decide +kernel
theorem fineAt0Block8 : List.map (gross (eligible w0) s.q) [16,17] = (kept0.drop 16).take 2 := by decide +kernel
theorem fineAt0Block9 : List.map (gross (eligible w0) s.q) [18] = (kept0.drop 18).take 1 := by decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
  simp only [List.map_append,fineAt0Block0,fineAt0Block1,fineAt0Block2,fineAt0Block3,fineAt0Block4,fineAt0Block5,fineAt0Block6,fineAt0Block7,fineAt0Block8,fineAt0Block9]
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
theorem lowAt0Block9 : List.map (gross (reject w1 r0) s.q) [18] = (low0.drop 18).take 1 := by decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
  simp only [List.map_append,lowAt0Block0,lowAt0Block1,lowAt0Block2,lowAt0Block3,lowAt0Block4,lowAt0Block5,lowAt0Block6,lowAt0Block7,lowAt0Block8,lowAt0Block9]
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
theorem billAt0Block9 : List.map (bill0) [18] = (wild1.drop 18).take 1 := by decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
  simp only [List.map_append,billAt0Block0,billAt0Block1,billAt0Block2,billAt0Block3,billAt0Block4,billAt0Block5,billAt0Block6,billAt0Block7,billAt0Block8,billAt0Block9]
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
