import Uniform2754ChainWarmProofTraceStream64Q13S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [19448445420886252449665417772046019940958487848783,2257648561388450161543433816220530766807508250707,64615546271328534170807035782348444523980771133,355477456288934695808103632681797079735545177,939845359298194076766301409313908516119540,1496935435468228021437855432059647934511,1583140461207483162421585437372937157,1165893891584667693741777008407451,609872431747684704365657112264,170098153262794593518302233,0,0,0,0]
def low2 := [3663993407398487833887325238,3857029836379769400401554804,3344034304633074745994469152,2239645683826162307151620134,1946703107629557155525168384,1161184027618214307999992778,1021924318535301889661247966,530335587728765305146100132,43438885732551468229973676,259334816076395608134770,0,0,0,0]
def wild3 := [10507956307006793553768737949494640,3676040064346849151340455410077353,290981923504416750013193112051060,24170950562390755969246333468170,3603339926788026066687518319429,473062439497084265283614005082,45134814655920324481137448744,3381874059660655663716890454,165002060546962388360084798,3283903771415077086670011,31613221552082073499602,11311576920416877356,2415369576151190,233259623774]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
