import Uniform2754ChainWarmProofTraceStream64Q18S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [48601927065066899484999285339961246847374178,6944573513502244560659969262351402970122448,227721120105859875624572642405313139344649,1775874714249620399326980755433234419872,7010940334033849686107113589583161050,17409060542511205483416179381883319,30069442674945522089833696275536,36457739198898252240839103825,0,0,0,0,0,0,0,0,0,0,0]
def low4 := [30296809794702553980610862068,30686268342864403216013845522,19712435293475709929358892917,16489828200704713272226720344,10651261806731982380499171149,6705958853314493032822406645,2189276880050799904358270481,42390532689654783344028468,41074199261677935531470,29249490717975046270,0,0,0,0,0,0,0,0,0]
def wild5 := [20667425555444271422519452215627,4673298797324919100827811703842,253399369022491557458214909431,24461823241808979298295746150,11460875344119764049311669566,6808841304435240748040293217,2198888316167521143367472722,43013033055168811782983173,67716552050224456465235,698298717378056855537,7211468658996288599,6669837465518414,4842840115531,2731692425,1173650,373,2,2,2]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem check4L0 : List.all [0] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L1 : List.all [1] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L2 : List.all [2] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L3 : List.all [3] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L4 : List.all [4] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L5 : List.all [5] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L6 : List.all [6] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L7 : List.all [7] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L8 : List.all [8] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L9 : List.all [9] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L10 : List.all [10] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L11 : List.all [11] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L12 : List.all [12] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L13 : List.all [13] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L14 : List.all [14] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L15 : List.all [15] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L16 : List.all [16] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L17 : List.all [17] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L18 : List.all [18] (part s 4 w4 cached4) = true := by decide +kernel
theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] ++ [16] ++ [17] ++ [18]) by decide +kernel]
  simp only [List.all_append,check4L0,check4L1,check4L2,check4L3,check4L4,check4L5,check4L6,check4L7,check4L8,check4L9,check4L10,check4L11,check4L12,check4L13,check4L14,check4L15,check4L16,check4L17,check4L18,Bool.and_self]
theorem fineAt4Block0 : List.map (gross (eligible w4) s.q) [0,1] = (kept4.drop 0).take 2 := by decide +kernel
theorem fineAt4Block1 : List.map (gross (eligible w4) s.q) [2,3] = (kept4.drop 2).take 2 := by decide +kernel
theorem fineAt4Block2 : List.map (gross (eligible w4) s.q) [4,5] = (kept4.drop 4).take 2 := by decide +kernel
theorem fineAt4Block3 : List.map (gross (eligible w4) s.q) [6,7] = (kept4.drop 6).take 2 := by decide +kernel
theorem fineAt4Block4 : List.map (gross (eligible w4) s.q) [8,9] = (kept4.drop 8).take 2 := by decide +kernel
theorem fineAt4Block5 : List.map (gross (eligible w4) s.q) [10,11] = (kept4.drop 10).take 2 := by decide +kernel
theorem fineAt4Block6 : List.map (gross (eligible w4) s.q) [12,13] = (kept4.drop 12).take 2 := by decide +kernel
theorem fineAt4Block7 : List.map (gross (eligible w4) s.q) [14,15] = (kept4.drop 14).take 2 := by decide +kernel
theorem fineAt4Block8 : List.map (gross (eligible w4) s.q) [16,17] = (kept4.drop 16).take 2 := by decide +kernel
theorem fineAt4Block9 : List.map (gross (eligible w4) s.q) [18] = (kept4.drop 18).take 1 := by decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
  simp only [List.map_append,fineAt4Block0,fineAt4Block1,fineAt4Block2,fineAt4Block3,fineAt4Block4,fineAt4Block5,fineAt4Block6,fineAt4Block7,fineAt4Block8,fineAt4Block9]
  decide +kernel
theorem lowAt4Block0 : List.map (gross (reject w5 r4) s.q) [0,1] = (low4.drop 0).take 2 := by decide +kernel
theorem lowAt4Block1 : List.map (gross (reject w5 r4) s.q) [2,3] = (low4.drop 2).take 2 := by decide +kernel
theorem lowAt4Block2 : List.map (gross (reject w5 r4) s.q) [4,5] = (low4.drop 4).take 2 := by decide +kernel
theorem lowAt4Block3 : List.map (gross (reject w5 r4) s.q) [6,7] = (low4.drop 6).take 2 := by decide +kernel
theorem lowAt4Block4 : List.map (gross (reject w5 r4) s.q) [8,9] = (low4.drop 8).take 2 := by decide +kernel
theorem lowAt4Block5 : List.map (gross (reject w5 r4) s.q) [10,11] = (low4.drop 10).take 2 := by decide +kernel
theorem lowAt4Block6 : List.map (gross (reject w5 r4) s.q) [12,13] = (low4.drop 12).take 2 := by decide +kernel
theorem lowAt4Block7 : List.map (gross (reject w5 r4) s.q) [14,15] = (low4.drop 14).take 2 := by decide +kernel
theorem lowAt4Block8 : List.map (gross (reject w5 r4) s.q) [16,17] = (low4.drop 16).take 2 := by decide +kernel
theorem lowAt4Block9 : List.map (gross (reject w5 r4) s.q) [18] = (low4.drop 18).take 1 := by decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
  simp only [List.map_append,lowAt4Block0,lowAt4Block1,lowAt4Block2,lowAt4Block3,lowAt4Block4,lowAt4Block5,lowAt4Block6,lowAt4Block7,lowAt4Block8,lowAt4Block9]
  decide +kernel
theorem billAt4Block0 : List.map (bill4) [0,1] = (wild5.drop 0).take 2 := by decide +kernel
theorem billAt4Block1 : List.map (bill4) [2,3] = (wild5.drop 2).take 2 := by decide +kernel
theorem billAt4Block2 : List.map (bill4) [4,5] = (wild5.drop 4).take 2 := by decide +kernel
theorem billAt4Block3 : List.map (bill4) [6,7] = (wild5.drop 6).take 2 := by decide +kernel
theorem billAt4Block4 : List.map (bill4) [8,9] = (wild5.drop 8).take 2 := by decide +kernel
theorem billAt4Block5 : List.map (bill4) [10,11] = (wild5.drop 10).take 2 := by decide +kernel
theorem billAt4Block6 : List.map (bill4) [12,13] = (wild5.drop 12).take 2 := by decide +kernel
theorem billAt4Block7 : List.map (bill4) [14,15] = (wild5.drop 14).take 2 := by decide +kernel
theorem billAt4Block8 : List.map (bill4) [16,17] = (wild5.drop 16).take 2 := by decide +kernel
theorem billAt4Block9 : List.map (bill4) [18] = (wild5.drop 18).take 1 := by decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13] ++ [14,15] ++ [16,17] ++ [18]) by decide +kernel]
  simp only [List.map_append,billAt4Block0,billAt4Block1,billAt4Block2,billAt4Block3,billAt4Block4,billAt4Block5,billAt4Block6,billAt4Block7,billAt4Block8,billAt4Block9]
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
