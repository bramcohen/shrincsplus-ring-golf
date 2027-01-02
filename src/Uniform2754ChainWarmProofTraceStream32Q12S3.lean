import Uniform2754ChainWarmProofTraceStream32Q12S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [48002005855055167339485219562646124842236155460,5891263506498503168494710366358952442344077912,172544139786430627065344825015283900203420012,928389367803087884215479540727289899783724,2359721008603630513576082762117943756593,3554822423160185308925652649657539370,3490957429352012921475229605346856,2333684578367945169686336369257,1071869470056437276482908356,0,0,0,0]
def low3 := [67929711699780672047016302,68525036250210865629858740,63823770931084977853851915,70382282896376552912558665,41294012887997594007522368,37132098739875435953390129,21318456394469927169218792,6707954999407789010914035,791474584849869440256959,237295387871855055385,0,0,0]
def wild4 := [29378560225017648793606318499311,7366282681096905874093167989734,415178629483194273929476451989,21546197534675264660414265226,2919885519988934997644240103,412217228694832930639597844,56343796805211185947770690,8969830726947713016370610,887755737166517734311307,2626194885132543011344,24801221305054560834,5989510497252519,646941137421]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem check3L0 : List.all [0,1] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L1 : List.all [2,3] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L2 : List.all [4,5] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L3 : List.all [6,7] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L4 : List.all [8,9] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L5 : List.all [10,11] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L6 : List.all [12] (part s 3 w3 cached3) = true := by decide +kernel
theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12]) by decide +kernel]
  simp only [List.all_append,check3L0,check3L1,check3L2,check3L3,check3L4,check3L5,check3L6,Bool.and_self]
theorem fineAt3Block0 : List.map (gross (eligible w3) s.q) [0,1,2,3] = (kept3.drop 0).take 4 := by decide +kernel
theorem fineAt3Block1 : List.map (gross (eligible w3) s.q) [4,5,6,7] = (kept3.drop 4).take 4 := by decide +kernel
theorem fineAt3Block2 : List.map (gross (eligible w3) s.q) [8,9,10,11] = (kept3.drop 8).take 4 := by decide +kernel
theorem fineAt3Block3 : List.map (gross (eligible w3) s.q) [12] = (kept3.drop 12).take 1 := by decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,fineAt3Block0,fineAt3Block1,fineAt3Block2,fineAt3Block3]
  decide +kernel
theorem lowAt3Block0 : List.map (gross (reject w4 r3) s.q) [0,1,2,3] = (low3.drop 0).take 4 := by decide +kernel
theorem lowAt3Block1 : List.map (gross (reject w4 r3) s.q) [4,5,6,7] = (low3.drop 4).take 4 := by decide +kernel
theorem lowAt3Block2 : List.map (gross (reject w4 r3) s.q) [8,9,10,11] = (low3.drop 8).take 4 := by decide +kernel
theorem lowAt3Block3 : List.map (gross (reject w4 r3) s.q) [12] = (low3.drop 12).take 1 := by decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,lowAt3Block0,lowAt3Block1,lowAt3Block2,lowAt3Block3]
  decide +kernel
theorem billAt3Block0 : List.map (bill3) [0,1,2,3] = (wild4.drop 0).take 4 := by decide +kernel
theorem billAt3Block1 : List.map (bill3) [4,5,6,7] = (wild4.drop 4).take 4 := by decide +kernel
theorem billAt3Block2 : List.map (bill3) [8,9,10,11] = (wild4.drop 8).take 4 := by decide +kernel
theorem billAt3Block3 : List.map (bill3) [12] = (wild4.drop 12).take 1 := by decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12]) by decide +kernel]
  simp only [List.map_append,billAt3Block0,billAt3Block1,billAt3Block2,billAt3Block3]
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
