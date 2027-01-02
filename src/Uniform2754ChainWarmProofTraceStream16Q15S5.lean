import Uniform2754ChainWarmProofTraceStream16Q15S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [426107046452124335191154881166338242567448,56998021335672005799467869924579091883837,1775686935120997372778905516544616484848,11713807242929598421290554392543053027,37971817700263208021803340674603965,75623132205671165809066404533569,102255773531344971811950213692,92524515959353646786570516,0,0,0,0,0,0,0,0]
def low5 := [106357250062477626570814159,92275253778450116057940669,106294945472127737819026716,81739938518854772554230728,57002265722875566659691444,24960393962360016316251758,8006614261655612864787506,96507718695458480415415,68770359333765430057,35232941270951158,0,0,0,0,0,0]
def wild6 := [35720790287237446259717706612,7234455560526650207613967676,426124855837488649135676067,90023176225491326387814544,57726965942812054823148307,25051187095296414478430325,8015072033151167931377313,97054570197466276883628,92116441231035962325,618204362833992188,6170408389618171,3632548093652,1533003706,439293,78,2]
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
theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15]) by decide +kernel]
  simp only [List.all_append,check5L0,check5L1,check5L2,check5L3,check5L4,check5L5,check5L6,check5L7,check5L8,check5L9,check5L10,check5L11,check5L12,check5L13,check5L14,check5L15,Bool.and_self]
theorem fineAt5Block0 : List.map (gross (eligible w5) s.q) [0,1] = (kept5.drop 0).take 2 := by decide +kernel
theorem fineAt5Block1 : List.map (gross (eligible w5) s.q) [2,3] = (kept5.drop 2).take 2 := by decide +kernel
theorem fineAt5Block2 : List.map (gross (eligible w5) s.q) [4,5] = (kept5.drop 4).take 2 := by decide +kernel
theorem fineAt5Block3 : List.map (gross (eligible w5) s.q) [6,7] = (kept5.drop 6).take 2 := by decide +kernel
theorem fineAt5Block4 : List.map (gross (eligible w5) s.q) [8,9] = (kept5.drop 8).take 2 := by decide +kernel
theorem fineAt5Block5 : List.map (gross (eligible w5) s.q) [10,11] = (kept5.drop 10).take 2 := by decide +kernel
theorem fineAt5Block6 : List.map (gross (eligible w5) s.q) [12,13] = (kept5.drop 12).take 2 := by decide +kernel
theorem fineAt5Block7 : List.map (gross (eligible w5) s.q) [14,15] = (kept5.drop 14).take 2 := by decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15]) by decide +kernel]
  simp only [List.map_append,fineAt5Block0,fineAt5Block1,fineAt5Block2,fineAt5Block3,fineAt5Block4,fineAt5Block5,fineAt5Block6,fineAt5Block7]
  decide +kernel
theorem lowAt5Block0 : List.map (gross (reject w6 r5) s.q) [0,1] = (low5.drop 0).take 2 := by decide +kernel
theorem lowAt5Block1 : List.map (gross (reject w6 r5) s.q) [2,3] = (low5.drop 2).take 2 := by decide +kernel
theorem lowAt5Block2 : List.map (gross (reject w6 r5) s.q) [4,5] = (low5.drop 4).take 2 := by decide +kernel
theorem lowAt5Block3 : List.map (gross (reject w6 r5) s.q) [6,7] = (low5.drop 6).take 2 := by decide +kernel
theorem lowAt5Block4 : List.map (gross (reject w6 r5) s.q) [8,9] = (low5.drop 8).take 2 := by decide +kernel
theorem lowAt5Block5 : List.map (gross (reject w6 r5) s.q) [10,11] = (low5.drop 10).take 2 := by decide +kernel
theorem lowAt5Block6 : List.map (gross (reject w6 r5) s.q) [12,13] = (low5.drop 12).take 2 := by decide +kernel
theorem lowAt5Block7 : List.map (gross (reject w6 r5) s.q) [14,15] = (low5.drop 14).take 2 := by decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15]) by decide +kernel]
  simp only [List.map_append,lowAt5Block0,lowAt5Block1,lowAt5Block2,lowAt5Block3,lowAt5Block4,lowAt5Block5,lowAt5Block6,lowAt5Block7]
  decide +kernel
theorem billAt5Block0 : List.map (bill5) [0,1] = (wild6.drop 0).take 2 := by decide +kernel
theorem billAt5Block1 : List.map (bill5) [2,3] = (wild6.drop 2).take 2 := by decide +kernel
theorem billAt5Block2 : List.map (bill5) [4,5] = (wild6.drop 4).take 2 := by decide +kernel
theorem billAt5Block3 : List.map (bill5) [6,7] = (wild6.drop 6).take 2 := by decide +kernel
theorem billAt5Block4 : List.map (bill5) [8,9] = (wild6.drop 8).take 2 := by decide +kernel
theorem billAt5Block5 : List.map (bill5) [10,11] = (wild6.drop 10).take 2 := by decide +kernel
theorem billAt5Block6 : List.map (bill5) [12,13] = (wild6.drop 12).take 2 := by decide +kernel
theorem billAt5Block7 : List.map (bill5) [14,15] = (wild6.drop 14).take 2 := by decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15]) by decide +kernel]
  simp only [List.map_append,billAt5Block0,billAt5Block1,billAt5Block2,billAt5Block3,billAt5Block4,billAt5Block5,billAt5Block6,billAt5Block7]
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
