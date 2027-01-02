import Uniform2754ChainWarmProofTraceStream64Q16S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [30685621507992615902745112468907938791349691486,4162471990393356585017087528654669278396974242,131477277399294343314534863897574678866531037,923291869795918219314882785872499347969161,3225280428623710854717263225670355270783,6988176966383058412835135225476225949,10383281490626302694054173212981531,11166300945111646446924230513625,8479738258764837430815421715,0,0,0,0,0,0,0,0]
def low3 := [11307502010645642781627472647,12321926818766282958800714897,9150361322863978651161395665,6431814366440468233832724332,5677843179823463580566940280,3971048527592130821816796235,1989873254108118224228512228,811039918540631924736477655,8609000563469795199888703,4971069109539156016590,0,0,0,0,0,0,0]
def wild4 := [1241645838665720355218828068769820,314019623438451367005973960052009,18003282343485553320035920413165,906925043691697930816538107896,120843994501816464043067651610,18912092292472742535528783529,3386909828669627276496577486,901453785815031147732150329,12472249492306998084865272,101618910514469455975173,1029183603465627976939,722278461596568364,378690218788558,143863669842,37443186,5979,2]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16]))))))))))))))))) by decide +kernel]
  iterate 16 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
