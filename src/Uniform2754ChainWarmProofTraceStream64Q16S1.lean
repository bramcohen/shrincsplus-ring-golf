import Uniform2754ChainWarmProofTraceStream64Q16S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [31727890065262110780304609797780596011938675745447318,4574885617710355645682094500887913316348148795190820,119221240488283777202993437502599929130914047497925,736645823337209211907559320064269948917789313352,2298680281084473653366243324091982472372915359,4483865301557588575815974340568560175597605,6027935918454260996368029118934678061560,5887257326348655258874485172959942519,4300549869241843603517972599384940,2304152077255528853188493182213,0,0,0,0,0,0,0]
def low1 := [6495747471500841420396334840,7167235258620562142525633937,5110774793485094520204949946,4235711727017698521144297915,4076135741405574502703757292,2478141906027410809785906653,1983318637253102739949062058,2119015591397066597124614219,744811664789201302822931076,209975625672368729226230238,0,0,0,0,0,0,0]
def wild2 := [27114939181492484995115205554756667211,14697168007474537678763373303149401713,2616703328487439695489391956187549084,542677808296321799663895509755255430,101421200875343884178329282181584488,13617302477939875190809895284442337,1277757532949811420257198946695696,82778044684213656260498059494454,3541241176225946247328619653881,88903809804545289125247725432,944421522085146884529298888,657410714421791692969665,341989841257430295423,128942894208812230,33315157585280,5280806404,387517]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem check1L0 : List.all [0] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L1 : List.all [1] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L2 : List.all [2] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L3 : List.all [3] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L4 : List.all [4] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L5 : List.all [5] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L6 : List.all [6] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L7 : List.all [7] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L8 : List.all [8] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L9 : List.all [9] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L10 : List.all [10] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L11 : List.all [11] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L12 : List.all [12] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L13 : List.all [13] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L14 : List.all [14] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L15 : List.all [15] (part s 1 w1 cached1) = true := by decide +kernel
theorem check1L16 : List.all [16] (part s 1 w1 cached1) = true := by decide +kernel
theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16]) by decide +kernel]
  simp only [List.all_append,check1L0,check1L1,check1L2,check1L3,check1L4,check1L5,check1L6,check1L7,check1L8,check1L9,check1L10,check1L11,check1L12,check1L13,check1L14,check1L15,check1L16,Bool.and_self]
theorem fineAt1Block0 : List.map (gross (eligible w1) s.q) [0,1] = (kept1.drop 0).take 2 := by decide +kernel
theorem fineAt1Block1 : List.map (gross (eligible w1) s.q) [2,3] = (kept1.drop 2).take 2 := by decide +kernel
theorem fineAt1Block2 : List.map (gross (eligible w1) s.q) [4,5] = (kept1.drop 4).take 2 := by decide +kernel
theorem fineAt1Block3 : List.map (gross (eligible w1) s.q) [6,7] = (kept1.drop 6).take 2 := by decide +kernel
theorem fineAt1Block4 : List.map (gross (eligible w1) s.q) [8,9] = (kept1.drop 8).take 2 := by decide +kernel
theorem fineAt1Block5 : List.map (gross (eligible w1) s.q) [10,11] = (kept1.drop 10).take 2 := by decide +kernel
theorem fineAt1Block6 : List.map (gross (eligible w1) s.q) [12,13] = (kept1.drop 12).take 2 := by decide +kernel
theorem fineAt1Block7 : List.map (gross (eligible w1) s.q) [14,15] = (kept1.drop 14).take 2 := by decide +kernel
theorem fineAt1Block8 : List.map (gross (eligible w1) s.q) [16] = (kept1.drop 16).take 1 := by decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,fineAt1Block0,fineAt1Block1,fineAt1Block2,fineAt1Block3,fineAt1Block4,fineAt1Block5,fineAt1Block6,fineAt1Block7,fineAt1Block8]
  decide +kernel
theorem lowAt1Block0 : List.map (gross (reject w2 r1) s.q) [0,1] = (low1.drop 0).take 2 := by decide +kernel
theorem lowAt1Block1 : List.map (gross (reject w2 r1) s.q) [2,3] = (low1.drop 2).take 2 := by decide +kernel
theorem lowAt1Block2 : List.map (gross (reject w2 r1) s.q) [4,5] = (low1.drop 4).take 2 := by decide +kernel
theorem lowAt1Block3 : List.map (gross (reject w2 r1) s.q) [6,7] = (low1.drop 6).take 2 := by decide +kernel
theorem lowAt1Block4 : List.map (gross (reject w2 r1) s.q) [8,9] = (low1.drop 8).take 2 := by decide +kernel
theorem lowAt1Block5 : List.map (gross (reject w2 r1) s.q) [10,11] = (low1.drop 10).take 2 := by decide +kernel
theorem lowAt1Block6 : List.map (gross (reject w2 r1) s.q) [12,13] = (low1.drop 12).take 2 := by decide +kernel
theorem lowAt1Block7 : List.map (gross (reject w2 r1) s.q) [14,15] = (low1.drop 14).take 2 := by decide +kernel
theorem lowAt1Block8 : List.map (gross (reject w2 r1) s.q) [16] = (low1.drop 16).take 1 := by decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,lowAt1Block0,lowAt1Block1,lowAt1Block2,lowAt1Block3,lowAt1Block4,lowAt1Block5,lowAt1Block6,lowAt1Block7,lowAt1Block8]
  decide +kernel
theorem billAt1Block0 : List.map (bill1) [0,1] = (wild2.drop 0).take 2 := by decide +kernel
theorem billAt1Block1 : List.map (bill1) [2,3] = (wild2.drop 2).take 2 := by decide +kernel
theorem billAt1Block2 : List.map (bill1) [4,5] = (wild2.drop 4).take 2 := by decide +kernel
theorem billAt1Block3 : List.map (bill1) [6,7] = (wild2.drop 6).take 2 := by decide +kernel
theorem billAt1Block4 : List.map (bill1) [8,9] = (wild2.drop 8).take 2 := by decide +kernel
theorem billAt1Block5 : List.map (bill1) [10,11] = (wild2.drop 10).take 2 := by decide +kernel
theorem billAt1Block6 : List.map (bill1) [12,13] = (wild2.drop 12).take 2 := by decide +kernel
theorem billAt1Block7 : List.map (bill1) [14,15] = (wild2.drop 14).take 2 := by decide +kernel
theorem billAt1Block8 : List.map (bill1) [16] = (wild2.drop 16).take 1 := by decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16]) by decide +kernel]
  simp only [List.map_append,billAt1Block0,billAt1Block1,billAt1Block2,billAt1Block3,billAt1Block4,billAt1Block5,billAt1Block6,billAt1Block7,billAt1Block8]
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
