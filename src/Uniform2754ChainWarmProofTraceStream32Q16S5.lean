import Uniform2754ChainWarmProofTraceStream32Q16S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [122580796138219215191003293866210467543153,16777924353079890930399197887788042831298,532066558175810831179151675985552588740,3729706349117246611901709243893827298,12989133243804100945428767140936145,28039451106307712011508324907172,41441211440793800998507208473,37813147716302806072234166,0,0,0,0,0,0,0,0,0]
def low5 := [271354065369880394840919226,338077285561601985587038343,287370133318904686509036436,161052925803160152794324317,117993947811294123302166408,52116201424596392280915247,7612867021623532190945311,45074357391914518542631,35992168831074431627,20875995495256908,0,0,0,0,0,0,0]
def wild6 := [24237314835804016988343146111,5259722952630951309527680173,514351935519015931877694124,167139173540189923898247853,118493351132917352757427114,52177152690484997843371125,7618519895097424621601261,45439747550767676980627,51602794087115254506,411427231847085962,4159191973360181,2918883925576,1530338386,581356,153,2,2]
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6

theorem check5L0 : List.all [0] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L1 : List.all [1] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L2 : List.all [2] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L3 : List.all [3] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L4 : List.all [4] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L5 : List.all [5] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L6 : List.all [6] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L7 : List.all [7] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L8 : List.all [8] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L9 : List.all [9] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L10 : List.all [10] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L11 : List.all [11] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L12 : List.all [12] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L13 : List.all [13] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L14 : List.all [14] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L15 : List.all [15] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L16 : List.all [16] (part s 5 w5 cached5) = true := by decide +kernel
theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16]) by decide +kernel]
  simp only [List.all_append,check5L0,check5L1,check5L2,check5L3,check5L4,check5L5,check5L6,check5L7,check5L8,check5L9,check5L10,check5L11,check5L12,check5L13,check5L14,check5L15,check5L16,Bool.and_self]
theorem fineAt5Block0 : List.map (gross (eligible w5) s.q) [0,1] = (kept5.drop 0).take 2 := by decide +kernel
theorem fineAt5Block1 : List.map (gross (eligible w5) s.q) [2,3] = (kept5.drop 2).take 2 := by decide +kernel
theorem fineAt5Block2 : List.map (gross (eligible w5) s.q) [4,5] = (kept5.drop 4).take 2 := by decide +kernel
theorem fineAt5Block3 : List.map (gross (eligible w5) s.q) [6,7] = (kept5.drop 6).take 2 := by decide +kernel
theorem fineAt5Block4 : List.map (gross (eligible w5) s.q) [8,9] = (kept5.drop 8).take 2 := by decide +kernel
theorem fineAt5Block5 : List.map (gross (eligible w5) s.q) [10,11] = (kept5.drop 10).take 2 := by decide +kernel
theorem fineAt5Block6 : List.map (gross (eligible w5) s.q) [12,13] = (kept5.drop 12).take 2 := by decide +kernel
theorem fineAt5Block7 : List.map (gross (eligible w5) s.q) [14,15] = (kept5.drop 14).take 2 := by decide +kernel
theorem fineAt5Block8 : List.map (gross (eligible w5) s.q) [16] = (kept5.drop 16).take 1 := by decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,fineAt5Block0,fineAt5Block1,fineAt5Block2,fineAt5Block3,fineAt5Block4,fineAt5Block5,fineAt5Block6,fineAt5Block7,fineAt5Block8]
  decide +kernel
theorem lowAt5Block0 : List.map (gross (reject w6 r5) s.q) [0,1] = (low5.drop 0).take 2 := by decide +kernel
theorem lowAt5Block1 : List.map (gross (reject w6 r5) s.q) [2,3] = (low5.drop 2).take 2 := by decide +kernel
theorem lowAt5Block2 : List.map (gross (reject w6 r5) s.q) [4,5] = (low5.drop 4).take 2 := by decide +kernel
theorem lowAt5Block3 : List.map (gross (reject w6 r5) s.q) [6,7] = (low5.drop 6).take 2 := by decide +kernel
theorem lowAt5Block4 : List.map (gross (reject w6 r5) s.q) [8,9] = (low5.drop 8).take 2 := by decide +kernel
theorem lowAt5Block5 : List.map (gross (reject w6 r5) s.q) [10,11] = (low5.drop 10).take 2 := by decide +kernel
theorem lowAt5Block6 : List.map (gross (reject w6 r5) s.q) [12,13] = (low5.drop 12).take 2 := by decide +kernel
theorem lowAt5Block7 : List.map (gross (reject w6 r5) s.q) [14,15] = (low5.drop 14).take 2 := by decide +kernel
theorem lowAt5Block8 : List.map (gross (reject w6 r5) s.q) [16] = (low5.drop 16).take 1 := by decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,lowAt5Block0,lowAt5Block1,lowAt5Block2,lowAt5Block3,lowAt5Block4,lowAt5Block5,lowAt5Block6,lowAt5Block7,lowAt5Block8]
  decide +kernel
theorem billAt5Block0 : List.map (bill5) [0,1] = (wild6.drop 0).take 2 := by decide +kernel
theorem billAt5Block1 : List.map (bill5) [2,3] = (wild6.drop 2).take 2 := by decide +kernel
theorem billAt5Block2 : List.map (bill5) [4,5] = (wild6.drop 4).take 2 := by decide +kernel
theorem billAt5Block3 : List.map (bill5) [6,7] = (wild6.drop 6).take 2 := by decide +kernel
theorem billAt5Block4 : List.map (bill5) [8,9] = (wild6.drop 8).take 2 := by decide +kernel
theorem billAt5Block5 : List.map (bill5) [10,11] = (wild6.drop 10).take 2 := by decide +kernel
theorem billAt5Block6 : List.map (bill5) [12,13] = (wild6.drop 12).take 2 := by decide +kernel
theorem billAt5Block7 : List.map (bill5) [14,15] = (wild6.drop 14).take 2 := by decide +kernel
theorem billAt5Block8 : List.map (bill5) [16] = (wild6.drop 16).take 1 := by decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,billAt5Block0,billAt5Block1,billAt5Block2,billAt5Block3,billAt5Block4,billAt5Block5,billAt5Block6,billAt5Block7,billAt5Block8]
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
