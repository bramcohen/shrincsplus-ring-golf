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

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
