import Uniform2754ChainWarmProofTraceStream32Q11S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [30224116169847248357045430358508806399264084,3616795623733470426865618957286190805345635,103644132266072354853167336051709512065958,497609469586872705265171961878335669148,1104461928707021232458078659653792639,1425422068557973691921946815979253,1172777816389146641728958647148,632401213018639574357595136,0,0,0,0]
def low4 := [73329133619722375999605934,83776935182019615140306228,45409772300687452677500354,43866486255095164192170233,28614039921768988408435116,16956412324773298612443515,5849141788612300704756086,539574585226219124868499,194909839435801971715,44396643994758687,0,0]
def wild5 := [11364815524721380006239284339,2329081016475635466235240211,147882786636235405078712727,47264601854637240910905794,28998134436472516865794488,17005533641195496110732828,5853713084140838129475912,539869507358804072249687,207453717208265053983,355063500679423331,3204861946279200,390627875136]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem check4L0 : List.all [0,1] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L1 : List.all [2,3] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L2 : List.all [4,5] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L3 : List.all [6,7] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L4 : List.all [8,9] (part s 4 w4 cached4) = true := by decide +kernel
theorem check4L5 : List.all [10,11] (part s 4 w4 cached4) = true := by decide +kernel
theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11]) by decide +kernel]
  simp only [List.all_append,check4L0,check4L1,check4L2,check4L3,check4L4,check4L5,Bool.and_self]
theorem fineAt4Block0 : List.map (gross (eligible w4) s.q) [0,1,2,3] = (kept4.drop 0).take 4 := by decide +kernel
theorem fineAt4Block1 : List.map (gross (eligible w4) s.q) [4,5,6,7] = (kept4.drop 4).take 4 := by decide +kernel
theorem fineAt4Block2 : List.map (gross (eligible w4) s.q) [8,9,10,11] = (kept4.drop 8).take 4 := by decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,fineAt4Block0,fineAt4Block1,fineAt4Block2]
  decide +kernel
theorem lowAt4Block0 : List.map (gross (reject w5 r4) s.q) [0,1,2,3] = (low4.drop 0).take 4 := by decide +kernel
theorem lowAt4Block1 : List.map (gross (reject w5 r4) s.q) [4,5,6,7] = (low4.drop 4).take 4 := by decide +kernel
theorem lowAt4Block2 : List.map (gross (reject w5 r4) s.q) [8,9,10,11] = (low4.drop 8).take 4 := by decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,lowAt4Block0,lowAt4Block1,lowAt4Block2]
  decide +kernel
theorem billAt4Block0 : List.map (bill4) [0,1,2,3] = (wild5.drop 0).take 4 := by decide +kernel
theorem billAt4Block1 : List.map (bill4) [4,5,6,7] = (wild5.drop 4).take 4 := by decide +kernel
theorem billAt4Block2 : List.map (bill4) [8,9,10,11] = (wild5.drop 8).take 4 := by decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11]) by decide +kernel]
  simp only [List.map_append,billAt4Block0,billAt4Block1,billAt4Block2]
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
