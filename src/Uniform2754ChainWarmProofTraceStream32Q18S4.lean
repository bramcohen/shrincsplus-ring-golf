import Uniform2754ChainWarmProofTraceStream32Q18S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [192370993124515153816981514433509631025297809,27548169409581011755227195739282183662067055,904436347923815805908495908142873709572074,7064417493878183788885268437284639921754,27932560912560005710236715859790625912,69464017072228582276358134379285635,120180547866738569000623146746549,152845575735804452079601044601,124801201844951292264981310,0,0,0,0,0,0,0,0,0,0]
def low4 := [948952368649090846818272057,1027856622234366683220159174,766834569105329684567718694,553319245960640403371941735,516986699434313456500547216,358562881270786175099070950,169770938645543654440013276,31682317453073874788345191,163659939595416215333679,116604268968602618500,0,0,0,0,0,0,0,0,0]
def wild5 := [70300867070731704204974677072634,16114516644088074608297959070894,828253447369350849655342250306,30585336494462814738986894510,3711561473450463502254863747,766872061621147503582857516,207944395384572901494694415,34155014999326359545268189,269490639570732340189636,2774233836154483686041,28645842326952262471,26496483568440049,19240112089195,10853584452,4663511,1477,2,2,2]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18]))))))))))))))))))) by decide +kernel]
  iterate 18 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
