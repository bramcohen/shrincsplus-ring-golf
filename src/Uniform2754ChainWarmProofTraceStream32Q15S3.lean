import Uniform2754ChainWarmProofTraceStream32Q15S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [97072259123911290731688294456184571307940330470,12954569597417510504504490281479874938973339625,403925485753357084083271231554910178636471319,2713662003683566222847005913282476749067991,8982654964601531103670552901386850289324,18288329139586795374862476279291422125,25302482072094303630798255003841841,25074336184835541136919988749628,18278249401264250798414541453,6943669978061455561931542,0,0,0,0,0,0]
def low3 := [190319802935770465887620256,187459221854663671817503343,161787478953031418475452398,182952315016884131964260259,124860857714465828420905836,110493630361075310033240571,65002808422245283963876978,32707707484820801444451597,5793226712721815546855494,7759163367354688781427,0,0,0,0,0,0]
def wild4 := [1426933767621452814100930231980767,375201727634184962116583515171719,22226909317131490788585203606328,1201553182272754591078062673669,159244111852669150124466408689,20805762752581832046198937935,1999454579308295776766151898,157827160002413409984412247,11133939314015552609210457,141084384765898047695131,1410890258958752918095,831238065756953921,351073794340784,100683041141,17577711,1413]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem check3L0 : List.all [0] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L1 : List.all [1] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L2 : List.all [2] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L3 : List.all [3] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L4 : List.all [4] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L5 : List.all [5] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L6 : List.all [6] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L7 : List.all [7] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L8 : List.all [8] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L9 : List.all [9] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L10 : List.all [10] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L11 : List.all [11] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L12 : List.all [12] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L13 : List.all [13] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L14 : List.all [14] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L15 : List.all [15] (part s 3 w3 cached3) = true := by decide +kernel
theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15]) by decide +kernel]
  simp only [List.all_append,check3L0,check3L1,check3L2,check3L3,check3L4,check3L5,check3L6,check3L7,check3L8,check3L9,check3L10,check3L11,check3L12,check3L13,check3L14,check3L15,Bool.and_self]
theorem fineAt3Block0 : List.map (gross (eligible w3) s.q) [0,1] = (kept3.drop 0).take 2 := by decide +kernel
theorem fineAt3Block1 : List.map (gross (eligible w3) s.q) [2,3] = (kept3.drop 2).take 2 := by decide +kernel
theorem fineAt3Block2 : List.map (gross (eligible w3) s.q) [4,5] = (kept3.drop 4).take 2 := by decide +kernel
theorem fineAt3Block3 : List.map (gross (eligible w3) s.q) [6,7] = (kept3.drop 6).take 2 := by decide +kernel
theorem fineAt3Block4 : List.map (gross (eligible w3) s.q) [8,9] = (kept3.drop 8).take 2 := by decide +kernel
theorem fineAt3Block5 : List.map (gross (eligible w3) s.q) [10,11] = (kept3.drop 10).take 2 := by decide +kernel
theorem fineAt3Block6 : List.map (gross (eligible w3) s.q) [12,13] = (kept3.drop 12).take 2 := by decide +kernel
theorem fineAt3Block7 : List.map (gross (eligible w3) s.q) [14,15] = (kept3.drop 14).take 2 := by decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15]) by decide +kernel]
  simp only [List.map_append,fineAt3Block0,fineAt3Block1,fineAt3Block2,fineAt3Block3,fineAt3Block4,fineAt3Block5,fineAt3Block6,fineAt3Block7]
  decide +kernel
theorem lowAt3Block0 : List.map (gross (reject w4 r3) s.q) [0,1] = (low3.drop 0).take 2 := by decide +kernel
theorem lowAt3Block1 : List.map (gross (reject w4 r3) s.q) [2,3] = (low3.drop 2).take 2 := by decide +kernel
theorem lowAt3Block2 : List.map (gross (reject w4 r3) s.q) [4,5] = (low3.drop 4).take 2 := by decide +kernel
theorem lowAt3Block3 : List.map (gross (reject w4 r3) s.q) [6,7] = (low3.drop 6).take 2 := by decide +kernel
theorem lowAt3Block4 : List.map (gross (reject w4 r3) s.q) [8,9] = (low3.drop 8).take 2 := by decide +kernel
theorem lowAt3Block5 : List.map (gross (reject w4 r3) s.q) [10,11] = (low3.drop 10).take 2 := by decide +kernel
theorem lowAt3Block6 : List.map (gross (reject w4 r3) s.q) [12,13] = (low3.drop 12).take 2 := by decide +kernel
theorem lowAt3Block7 : List.map (gross (reject w4 r3) s.q) [14,15] = (low3.drop 14).take 2 := by decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15]) by decide +kernel]
  simp only [List.map_append,lowAt3Block0,lowAt3Block1,lowAt3Block2,lowAt3Block3,lowAt3Block4,lowAt3Block5,lowAt3Block6,lowAt3Block7]
  decide +kernel
theorem billAt3Block0 : List.map (bill3) [0,1] = (wild4.drop 0).take 2 := by decide +kernel
theorem billAt3Block1 : List.map (bill3) [2,3] = (wild4.drop 2).take 2 := by decide +kernel
theorem billAt3Block2 : List.map (bill3) [4,5] = (wild4.drop 4).take 2 := by decide +kernel
theorem billAt3Block3 : List.map (bill3) [6,7] = (wild4.drop 6).take 2 := by decide +kernel
theorem billAt3Block4 : List.map (bill3) [8,9] = (wild4.drop 8).take 2 := by decide +kernel
theorem billAt3Block5 : List.map (bill3) [10,11] = (wild4.drop 10).take 2 := by decide +kernel
theorem billAt3Block6 : List.map (bill3) [12,13] = (wild4.drop 12).take 2 := by decide +kernel
theorem billAt3Block7 : List.map (bill3) [14,15] = (wild4.drop 14).take 2 := by decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15]) by decide +kernel]
  simp only [List.map_append,billAt3Block0,billAt3Block1,billAt3Block2,billAt3Block3,billAt3Block4,billAt3Block5,billAt3Block6,billAt3Block7]
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
