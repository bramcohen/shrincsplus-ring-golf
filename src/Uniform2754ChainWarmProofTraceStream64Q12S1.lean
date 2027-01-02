import Uniform2754ChainWarmProofTraceStream64Q12S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [18060167795244394397263138951373343500969250039671363,2368542100343062643312024164025190788552002855851597,54379105465595480959749258055957144124612500302266,249463632180818408104004161894598486610848389220,549880752498390679934533394408077550528891278,724734080359207962218575591230258886583185,626246775955222863758862626393251013622,369909494438519738527092291816903157,151192273676910919463427022431589,41577263699775072650352192832,0,0,0]
def low1 := [45694556784540942786215636,28556109918419605344885780,18692453792882324559653432,36991789637890489115315075,112080643319428997305098830,281526424720592297672589046,539395787540465054885633662,259312069504661153254945047,102091284136730501458701945,11775649533351398668712509,0,0,0]
def wild2 := [261719592688455517663755783560430069,139160100091508997039397735925089431,23321096561788113468520815970024771,4697881930722233173389107386317199,874667055131250328231662566955680,117261255482782991138450000586102,10988116775715292495962726519662,710858095103182675945261367963,30401327241857715903975898481,765203598245629630762747368,7827104019257197973947639,1870203820426515265768,199944564195840191]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
