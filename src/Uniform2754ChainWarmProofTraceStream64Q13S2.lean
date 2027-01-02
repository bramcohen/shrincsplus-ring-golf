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

theorem check2L0 : List.all [0,1] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L1 : List.all [2,3] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L2 : List.all [4,5] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L3 : List.all [6,7] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L4 : List.all [8,9] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L5 : List.all [10,11] (part s 2 w2 cached2) = true := by decide +kernel
theorem check2L6 : List.all [12,13] (part s 2 w2 cached2) = true := by decide +kernel
theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check2L0,check2L1,check2L2,check2L3,check2L4,check2L5,check2L6,Bool.and_self]
theorem fineAt2Block0 : List.map (gross (eligible w2) s.q) [0,1,2,3] = (kept2.drop 0).take 4 := by decide +kernel
theorem fineAt2Block1 : List.map (gross (eligible w2) s.q) [4,5,6,7] = (kept2.drop 4).take 4 := by decide +kernel
theorem fineAt2Block2 : List.map (gross (eligible w2) s.q) [8,9,10,11] = (kept2.drop 8).take 4 := by decide +kernel
theorem fineAt2Block3 : List.map (gross (eligible w2) s.q) [12,13] = (kept2.drop 12).take 2 := by decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt2Block0,fineAt2Block1,fineAt2Block2,fineAt2Block3]
  decide +kernel
theorem lowAt2Block0 : List.map (gross (reject w3 r2) s.q) [0,1,2,3] = (low2.drop 0).take 4 := by decide +kernel
theorem lowAt2Block1 : List.map (gross (reject w3 r2) s.q) [4,5,6,7] = (low2.drop 4).take 4 := by decide +kernel
theorem lowAt2Block2 : List.map (gross (reject w3 r2) s.q) [8,9,10,11] = (low2.drop 8).take 4 := by decide +kernel
theorem lowAt2Block3 : List.map (gross (reject w3 r2) s.q) [12,13] = (low2.drop 12).take 2 := by decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt2Block0,lowAt2Block1,lowAt2Block2,lowAt2Block3]
  decide +kernel
theorem billAt2Block0 : List.map (bill2) [0,1,2,3] = (wild3.drop 0).take 4 := by decide +kernel
theorem billAt2Block1 : List.map (bill2) [4,5,6,7] = (wild3.drop 4).take 4 := by decide +kernel
theorem billAt2Block2 : List.map (bill2) [8,9,10,11] = (wild3.drop 8).take 4 := by decide +kernel
theorem billAt2Block3 : List.map (bill2) [12,13] = (wild3.drop 12).take 2 := by decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt2Block0,billAt2Block1,billAt2Block2,billAt2Block3]
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
