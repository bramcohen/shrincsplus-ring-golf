import Uniform2754ChainWarmProofTraceStream32Q17S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [146088658185380694210932570517467101443778737803,20480593773686426769452209402620118109705119477,662993947163173637589569438171667973287492783,5018821692950462943844794524911534822989397,19115589770696902398314269111875748641820,45531815982836283283700582713832539919,74980310103734886833952513355331151,90189693622227714360002189050952,81646721276962897268974934068,51134364438089721544198714,0,0,0,0,0,0,0,0]
def low3 := [533757191074394835776903159,590482430826025807762052792,541121962300013499761071548,357973550052479175086425566,364101773220464496518485578,198395688346791870534319158,155388829792320753110046275,64472861254231807905384430,10098074416460018210756563,47176771778066192635297,0,0,0,0,0,0,0,0]
def wild4 := [9977408489612722574413628958460691,2698778025733262985703915364743723,164886982993300051686593932049015,9137322011484283653762987541330,1200363410292477395310212739208,156019662398031956660686334859,14727436714738946927229081542,1007825641858782770988079252,50431310640029466194418793,1057869923914959747706147,10827011227220877792235,8819122778432237323,5522343685940114,2610932292098,902383473,215272,33,2]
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
theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16] ++ [17]) by decide +kernel]
  simp only [List.all_append,check3L0,check3L1,check3L2,check3L3,check3L4,check3L5,check3L6,check3L7,check3L8,check3L9,check3L10,check3L11,check3L12,check3L13,check3L14,check3L15,check3L16,check3L17,Bool.and_self]
theorem fineAt3Block0 : List.map (gross (eligible w3) s.q) [0,1] = (kept3.drop 0).take 2 := by decide +kernel
theorem fineAt3Block1 : List.map (gross (eligible w3) s.q) [2,3] = (kept3.drop 2).take 2 := by decide +kernel
theorem fineAt3Block2 : List.map (gross (eligible w3) s.q) [4,5] = (kept3.drop 4).take 2 := by decide +kernel
theorem fineAt3Block3 : List.map (gross (eligible w3) s.q) [6,7] = (kept3.drop 6).take 2 := by decide +kernel
theorem fineAt3Block4 : List.map (gross (eligible w3) s.q) [8,9] = (kept3.drop 8).take 2 := by decide +kernel
theorem fineAt3Block5 : List.map (gross (eligible w3) s.q) [10,11] = (kept3.drop 10).take 2 := by decide +kernel
theorem fineAt3Block6 : List.map (gross (eligible w3) s.q) [12,13] = (kept3.drop 12).take 2 := by decide +kernel
theorem fineAt3Block7 : List.map (gross (eligible w3) s.q) [14,15] = (kept3.drop 14).take 2 := by decide +kernel
theorem fineAt3Block8 : List.map (gross (eligible w3) s.q) [16,17] = (kept3.drop 16).take 2 := by decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17]) by decide +kernel]
  simp only [List.map_append,fineAt3Block0,fineAt3Block1,fineAt3Block2,fineAt3Block3,fineAt3Block4,fineAt3Block5,fineAt3Block6,fineAt3Block7,fineAt3Block8]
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
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17]) by decide +kernel]
  simp only [List.map_append,lowAt3Block0,lowAt3Block1,lowAt3Block2,lowAt3Block3,lowAt3Block4,lowAt3Block5,lowAt3Block6,lowAt3Block7,lowAt3Block8]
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
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17]) by decide +kernel]
  simp only [List.map_append,billAt3Block0,billAt3Block1,billAt3Block2,billAt3Block3,billAt3Block4,billAt3Block5,billAt3Block6,billAt3Block7,billAt3Block8]
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
