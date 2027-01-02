import Uniform2754ChainWarmProofTraceStream64Q12S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [12502501185016466957357532198268463308352750112,1519795785686900275211854014619392287009035813,44234572320624691893409815569486165803886964,233469369346005301081921280723372227625155,581387911277117965412429423457154626156,857806319016896470933392203171559217,824982250380495867971409551601619,539819815444074409062204799227,188880830920502487327241128,0,0,0,0]
def low3 := [2613676094445449978325803995,2481990614631108354453744660,2012695828185850265948562245,1796144292671932319451306692,1099363750512275307405465823,922943613969447274507715049,481259514919896169819648791,32603675739216459018806759,200736468069464074406582,60076903678954897335,0,0,0]
def wild4 := [9331947358415520177473023782936,2208108745916711975277567467933,120357564470189629471061380583,7412651988578235519290028868,1833812974002495416070758833,1018526988414963802674759819,490185818183538182316406781,33180228169914566312969688,225284743367629534675059,669346310070959655062,6326630228395935233,1526414561705874,164712274620]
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
