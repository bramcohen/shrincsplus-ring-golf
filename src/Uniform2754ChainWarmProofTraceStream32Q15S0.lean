import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨32,15,1,2690730259613383279218683,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,0,199268392637546211977321,196667126441950782789319,914124301841821806623,121205494947144780]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [36354226220151104066413963569924129631050055500619673520,12168052636393450474455146132716604295439635051460197624,469249462442057682384018676803162103174481758914439351,6750872868898967893514132942455161686345472694889330,53163831699615895823394400618826155336737093135446,274476253080984949893462145236579257906282174731,1011028008203793310955454538920534363085983100,2773468570012666238265520607145907348215458,5787682311061570374380242367868393283692,9256107023000652674452392694848045631,11302784727273145203463693914346883,10378845975586976966903603872570,6950360457854569652954607297,3012281928824908763174900,0,0]
def low0 := [0,0,0,0,0,0,0,0,811174992291872446343649,1071324708374096464431510,0,0,0,0,0,0]
def wild1 := [57553289207365496360922445115669237946,90750440890343706269263403216158251103,63852041023240685469669168788244618023,26418053493555650376235566381641888834,7128236567282233472579437457851935274,1313368468036753912303470486773812491,167617621379769871691675107177028413,14612663119832698278441586086794346,825097910744022975833567717197495,26531686777798905926139864904968,347874603407792364416311421836,179688766491450872784438464,66614536496524496703307,16786550343749913532,2577667095839414,182195646457]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15])))))))))))))))) by decide +kernel]
  iterate 15 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
