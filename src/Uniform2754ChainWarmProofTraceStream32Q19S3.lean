import Uniform2754ChainWarmProofTraceStream32Q19S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [211947254344347103918157830398853322863209332355,31084137702053364072628108897189250236240525901,1041990365235804507044728778929171234396417898,8747211243497180313071116401531928640218134,37596150564264113581044365687362683187203,102377508553145596583852936035171287459,195233559873404371791739091498061074,275782886589416779162033245601534,297836357920785275772747192688,218945357196989144827619180,0,0,0,0,0,0,0,0,0,0]
def low3 := [1651699515451490220431797689,1495384069168895913044912204,1351251525548919539178422723,1499957375118441217474257097,859834259039437714323700228,817906057278748764318142677,675848282187347099321375435,272606191931476628274729148,49843810722698935796206288,221799550156241614797236,0,0,0,0,0,0,0,0,0,0]
def wild4 := [51906486192691542963073361555479778,14411310804325924966892311132972793,906623744357934980243602008285517,51370031763636081257420134969678,6688746122434723861763262354583,867639430018843577789276411116,81770122552349562444817734982,5526775871854915292406634248,274839220523484879387891552,5880513949096117405710396,61347114227849763108374,63573284698244552745,52558092128308686,34469878714514,17716088479,6986623,2043,2,2,2]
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
theorem check3L16 : List.all [16] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L17 : List.all [17] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L18 : List.all [18] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L19 : List.all [19] (part s 3 w3 cached3) = true := by decide +kernel
theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16] ++ [17] ++ [18] ++ [19]) by decide +kernel]
  simp only [List.all_append,check3L0,check3L1,check3L2,check3L3,check3L4,check3L5,check3L6,check3L7,check3L8,check3L9,check3L10,check3L11,check3L12,check3L13,check3L14,check3L15,check3L16,check3L17,check3L18,check3L19,Bool.and_self]
theorem fineAt3Block0 : List.map (gross (eligible w3) s.q) [0,1] = (kept3.drop 0).take 2 := by decide +kernel
theorem fineAt3Block1 : List.map (gross (eligible w3) s.q) [2,3] = (kept3.drop 2).take 2 := by decide +kernel
theorem fineAt3Block2 : List.map (gross (eligible w3) s.q) [4,5] = (kept3.drop 4).take 2 := by decide +kernel
theorem fineAt3Block3 : List.map (gross (eligible w3) s.q) [6,7] = (kept3.drop 6).take 2 := by decide +kernel
theorem fineAt3Block4 : List.map (gross (eligible w3) s.q) [8,9] = (kept3.drop 8).take 2 := by decide +kernel
theorem fineAt3Block5 : List.map (gross (eligible w3) s.q) [10,11] = (kept3.drop 10).take 2 := by decide +kernel
theorem fineAt3Block6 : List.map (gross (eligible w3) s.q) [12,13] = (kept3.drop 12).take 2 := by decide +kernel
theorem fineAt3Block7 : List.map (gross (eligible w3) s.q) [14,15] = (kept3.drop 14).take 2 := by decide +kernel
theorem fineAt3Block8 : List.map (gross (eligible w3) s.q) [16,17] = (kept3.drop 16).take 2 := by decide +kernel
theorem fineAt3Block9 : List.map (gross (eligible w3) s.q) [18,19] = (kept3.drop 18).take 2 := by decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19]) by decide +kernel]
  simp only [List.map_append,fineAt3Block0,fineAt3Block1,fineAt3Block2,fineAt3Block3,fineAt3Block4,fineAt3Block5,fineAt3Block6,fineAt3Block7,fineAt3Block8,fineAt3Block9]
  decide +kernel
theorem lowAt3Block0 : List.map (gross (reject w4 r3) s.q) [0,1] = (low3.drop 0).take 2 := by decide +kernel
theorem lowAt3Block1 : List.map (gross (reject w4 r3) s.q) [2,3] = (low3.drop 2).take 2 := by decide +kernel
theorem lowAt3Block2 : List.map (gross (reject w4 r3) s.q) [4,5] = (low3.drop 4).take 2 := by decide +kernel
theorem lowAt3Block3 : List.map (gross (reject w4 r3) s.q) [6,7] = (low3.drop 6).take 2 := by decide +kernel
theorem lowAt3Block4 : List.map (gross (reject w4 r3) s.q) [8,9] = (low3.drop 8).take 2 := by decide +kernel
theorem lowAt3Block5 : List.map (gross (reject w4 r3) s.q) [10,11] = (low3.drop 10).take 2 := by decide +kernel
theorem lowAt3Block6 : List.map (gross (reject w4 r3) s.q) [12,13] = (low3.drop 12).take 2 := by decide +kernel
theorem lowAt3Block7 : List.map (gross (reject w4 r3) s.q) [14,15] = (low3.drop 14).take 2 := by decide +kernel
theorem lowAt3Block8 : List.map (gross (reject w4 r3) s.q) [16,17] = (low3.drop 16).take 2 := by decide +kernel
theorem lowAt3Block9 : List.map (gross (reject w4 r3) s.q) [18,19] = (low3.drop 18).take 2 := by decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19]) by decide +kernel]
  simp only [List.map_append,lowAt3Block0,lowAt3Block1,lowAt3Block2,lowAt3Block3,lowAt3Block4,lowAt3Block5,lowAt3Block6,lowAt3Block7,lowAt3Block8,lowAt3Block9]
  decide +kernel
theorem billAt3Block0 : List.map (bill3) [0,1] = (wild4.drop 0).take 2 := by decide +kernel
theorem billAt3Block1 : List.map (bill3) [2,3] = (wild4.drop 2).take 2 := by decide +kernel
theorem billAt3Block2 : List.map (bill3) [4,5] = (wild4.drop 4).take 2 := by decide +kernel
theorem billAt3Block3 : List.map (bill3) [6,7] = (wild4.drop 6).take 2 := by decide +kernel
theorem billAt3Block4 : List.map (bill3) [8,9] = (wild4.drop 8).take 2 := by decide +kernel
theorem billAt3Block5 : List.map (bill3) [10,11] = (wild4.drop 10).take 2 := by decide +kernel
theorem billAt3Block6 : List.map (bill3) [12,13] = (wild4.drop 12).take 2 := by decide +kernel
theorem billAt3Block7 : List.map (bill3) [14,15] = (wild4.drop 14).take 2 := by decide +kernel
theorem billAt3Block8 : List.map (bill3) [16,17] = (wild4.drop 16).take 2 := by decide +kernel
theorem billAt3Block9 : List.map (bill3) [18,19] = (wild4.drop 18).take 2 := by decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18,19]) by decide +kernel]
  simp only [List.map_append,billAt3Block0,billAt3Block1,billAt3Block2,billAt3Block3,billAt3Block4,billAt3Block5,billAt3Block6,billAt3Block7,billAt3Block8,billAt3Block9]
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
