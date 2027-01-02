import Uniform2754ChainWarmProofTraceStream16Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 := [186754274888569759714780524908467454139433906,23126694325139720417735022719263728013956282,679350878360826144287891115503656302077895,3589835615371555049068842985156239697618,8934578068598394748288083741907069986,13164420923730976421302212190016734,12637388875769814951571506061451,8250639745251178907449876036,2783388616345811505848989,0,0,0,0]
def low4 := [38117537652315932947483044,40502415433370528969933175,27993404984120660722595655,23980505868818606351213681,15717627760538499273222474,13545599932069033385576245,7430769520346019604848323,530110015131946434367762,3219578573933996157706,969605767099055673,0,0,0]
def wild5 := [307379731616670523342887696439,62907380407296559074570110332,2946595901861681842896000720,122518268238837840287845299,27059425341960421398132091,15011832899561257878066139,7567663510744447841221755,538952194766656771287426,3596072560580052116148,10314228124970160771,97041156198035017,23417205590828,2527309637]
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5

theorem rows4 : (List.range (s.q+1)).all (part s 4 w4 cached4) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt4 : (List.range (s.q+1)).map (gross (reject w5 r4) s.q) = low4 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt4 : (List.range (s.q+1)).map (bill4) = wild5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  pinned (advance h4 (by decide) rows4) fineAt4 lowAt4 billAt4
#print axioms h5
