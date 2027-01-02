import Uniform2754ChainWarmProofTraceStream64Q19S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [53979530783309425471411560342527794634154806562,7848031355902006505759900854607105203571682857,261425656101096531110653819549572060056772532,2157801836667633474829668301392804485610465,9104762436047236204584901997268917816255,24326428103957104137343182711134270462,45505919868970209645219910044657259,63038714863226864695958959833352,63862355429739648676474433644,0,0,0,0,0,0,0,0,0,0,0]
def low3 := [48966866727400790872202081581,46028830157695866970590044101,44652984324953002055392006772,41350796240850454078255914904,24720936650923895301768682279,19579721051841608890808819132,11495326616895684307698759050,3052319466483462326449159317,71294546685518260531323939,55202636896298631209504,0,0,0,0,0,0,0,0,0,0]
def wild4 := [16294055233961124412726088246075255,4303816214894146079398034556525481,258034854747539193309833127756569,13380583916285315672058931922792,1700735984219500622293387553209,236280095575028970759705175172,31768483062749582419886985945,4365983060632982341419255586,127556925132007068297542221,1470473222124078443560377,15344140910118797552728,15888941101789965117,13125971347082479,8602065911326,4417754170,1740890,510,2,2,2]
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
