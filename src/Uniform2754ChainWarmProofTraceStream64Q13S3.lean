import Uniform2754ChainWarmProofTraceStream64Q13S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [15960584527431764235253411538330236697692673662,1998631482757496316238960494133802458540420271,59461074633081301871748063730625272285844635,340522365332542639478119606314794594913026,934808425479760097857465309749472883489,1542830603021598437134571467116961610,1688029442061668960008604324896243,1283818572132198973478074700134,650034938509040629345113433,0,0,0,0,0]
def low3 := [3492624683930672661311426468,3973909900861846431053868057,3522167057429729220359713729,2342559994634454233274559966,2053303529665508003004479029,1032444305254669614561919447,466720409654696302546379792,100799530859427655554145918,594539837242200954526122,220360451845667304745,0,0,0,0]
def wild4 := [40818686550196403239012419387206,9828658776869672399391186390532,539723586794223789757470386761,28158246774279383074398247005,5411782115295248546604316380,1469304341338733102673825613,507534621265984752938122045,103437218952972009880012930,706954842211210189637614,3016278764774845903875,29221615862848791555,10479760864148186,2242749171096,217062620]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem check3L0 : List.all [0,1] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L1 : List.all [2,3] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L2 : List.all [4,5] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L3 : List.all [6,7] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L4 : List.all [8,9] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L5 : List.all [10,11] (part s 3 w3 cached3) = true := by decide +kernel
theorem check3L6 : List.all [12,13] (part s 3 w3 cached3) = true := by decide +kernel
theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check3L0,check3L1,check3L2,check3L3,check3L4,check3L5,check3L6,Bool.and_self]
theorem fineAt3Block0 : List.map (gross (eligible w3) s.q) [0,1,2,3] = (kept3.drop 0).take 4 := by decide +kernel
theorem fineAt3Block1 : List.map (gross (eligible w3) s.q) [4,5,6,7] = (kept3.drop 4).take 4 := by decide +kernel
theorem fineAt3Block2 : List.map (gross (eligible w3) s.q) [8,9,10,11] = (kept3.drop 8).take 4 := by decide +kernel
theorem fineAt3Block3 : List.map (gross (eligible w3) s.q) [12,13] = (kept3.drop 12).take 2 := by decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt3Block0,fineAt3Block1,fineAt3Block2,fineAt3Block3]
  decide +kernel
theorem lowAt3Block0 : List.map (gross (reject w4 r3) s.q) [0,1,2,3] = (low3.drop 0).take 4 := by decide +kernel
theorem lowAt3Block1 : List.map (gross (reject w4 r3) s.q) [4,5,6,7] = (low3.drop 4).take 4 := by decide +kernel
theorem lowAt3Block2 : List.map (gross (reject w4 r3) s.q) [8,9,10,11] = (low3.drop 8).take 4 := by decide +kernel
theorem lowAt3Block3 : List.map (gross (reject w4 r3) s.q) [12,13] = (low3.drop 12).take 2 := by decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt3Block0,lowAt3Block1,lowAt3Block2,lowAt3Block3]
  decide +kernel
theorem billAt3Block0 : List.map (bill3) [0,1,2,3] = (wild4.drop 0).take 4 := by decide +kernel
theorem billAt3Block1 : List.map (bill3) [4,5,6,7] = (wild4.drop 4).take 4 := by decide +kernel
theorem billAt3Block2 : List.map (bill3) [8,9,10,11] = (wild4.drop 8).take 4 := by decide +kernel
theorem billAt3Block3 : List.map (bill3) [12,13] = (wild4.drop 12).take 2 := by decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt3Block0,billAt3Block1,billAt3Block2,billAt3Block3]
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
