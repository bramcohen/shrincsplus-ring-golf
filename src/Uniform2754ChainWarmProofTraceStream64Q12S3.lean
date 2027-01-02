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

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
