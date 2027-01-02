import Uniform2754ChainWarmProofTraceStream16Q18S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [806286534853734389575945643203483412165191508435,117467124422847573130426999175610047885670254532,3915342352004791637808304672300234203115561509,32283321660376983717702272734576927108471250,135572734406390309834768513583503475471159,358914931489398902975551130449767939847,661835895772145904112191708552168986,898487790050362102955277813682547,926559540635452888317107839858,677139645565392690082128598,0,0,0,0,0,0,0,0,0]
def low3 := [732041433004353467975721033,701564764040770753083588903,556525509946522604977601654,657836598440291231521265227,454241172495668955482776080,395176707850238810293429861,187917324581808192045169546,138350575799772452335086999,59035237338962838406951742,506737904939744865049897,0,0,0,0,0,0,0,0,0]
def wild4 := [101846621790114072347392477053898835,28317668299518862335134634548558770,1785507715594001876953136533299838,103867609074210418749734211788350,13794765317080068888001853586698,1791844340960499493772551072825,167722596162341091197810430093,10985883666297776004593029642,523041912175619473859160619,12151067662313571777502482,125469938513942191299144,116334244787612391862,84678765740239453,47884364004290,20624944560,6542338,1443,2,2]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18]))))))))))))))))))) by decide +kernel]
  iterate 18 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
