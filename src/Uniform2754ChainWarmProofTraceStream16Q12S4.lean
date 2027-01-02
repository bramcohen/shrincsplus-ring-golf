import Uniform2754ChainWarmProofTraceStream16Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [186754274888569759714780524908467454139433906,23126694325139720417735022719263728013956282,679350878360826144287891115503656302077895,3589835615371555049068842985156239697618,8934578068598394748288083741907069986,13164420923730976421302212190016734,12637388875769814951571506061451,8250639745251178907449876036,2783388616345811505848989,0,0,0,0]
def low4 := [38117537652315932947483044,40502415433370528969933175,27993404984120660722595655,23980505868818606351213681,15717627760538499273222474,13545599932069033385576245,7430769520346019604848323,530110015131946434367762,3219578573933996157706,969605767099055673,0,0,0]
def wild5 := [307379731616670523342887696439,62907380407296559074570110332,2946595901861681842896000720,122518268238837840287845299,27059425341960421398132091,15011832899561257878066139,7567663510744447841221755,538952194766656771287426,3596072560580052116148,10314228124970160771,97041156198035017,23417205590828,2527309637]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem check4L0 : List.all [0,1] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L1 : List.all [2,3] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L2 : List.all [4,5] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L3 : List.all [6,7] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L4 : List.all [8,9] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L5 : List.all [10,11] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L6 : List.all [12] (part s 4 w4 cached4) = true := by decide +kernel
theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12]) by decide +kernel]
  simp only [List.all_append,check4L0,check4L1,check4L2,check4L3,check4L4,check4L5,check4L6,Bool.and_self]
theorem fineAt4Block0 : List.map (gross (eligible w4) s.q) [0,1,2,3] = (kept4.drop 0).take 4 := by decide +kernel
theorem fineAt4Block1 : List.map (gross (eligible w4) s.q) [4,5,6,7] = (kept4.drop 4).take 4 := by decide +kernel
theorem fineAt4Block2 : List.map (gross (eligible w4) s.q) [8,9,10,11] = (kept4.drop 8).take 4 := by decide +kernel
theorem fineAt4Block3 : List.map (gross (eligible w4) s.q) [12] = (kept4.drop 12).take 1 := by decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,fineAt4Block0,fineAt4Block1,fineAt4Block2,fineAt4Block3]
  decide +kernel
theorem lowAt4Block0 : List.map (gross (reject w5 r4) s.q) [0,1,2,3] = (low4.drop 0).take 4 := by decide +kernel
theorem lowAt4Block1 : List.map (gross (reject w5 r4) s.q) [4,5,6,7] = (low4.drop 4).take 4 := by decide +kernel
theorem lowAt4Block2 : List.map (gross (reject w5 r4) s.q) [8,9,10,11] = (low4.drop 8).take 4 := by decide +kernel
theorem lowAt4Block3 : List.map (gross (reject w5 r4) s.q) [12] = (low4.drop 12).take 1 := by decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,lowAt4Block0,lowAt4Block1,lowAt4Block2,lowAt4Block3]
  decide +kernel
theorem billAt4Block0 : List.map (bill4) [0,1,2,3] = (wild5.drop 0).take 4 := by decide +kernel
theorem billAt4Block1 : List.map (bill4) [4,5,6,7] = (wild5.drop 4).take 4 := by decide +kernel
theorem billAt4Block2 : List.map (bill4) [8,9,10,11] = (wild5.drop 8).take 4 := by decide +kernel
theorem billAt4Block3 : List.map (bill4) [12] = (wild5.drop 12).take 1 := by decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,billAt4Block0,billAt4Block1,billAt4Block2,billAt4Block3]
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
