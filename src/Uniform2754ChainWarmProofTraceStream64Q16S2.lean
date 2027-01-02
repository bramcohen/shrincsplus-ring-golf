import Uniform2754ChainWarmProofTraceStream64Q16S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [32730564208646076340027883168429094356855974069798,4164906282655022050851228741994222924279298854510,127438910113281012214645815206331615627188617967,863654069192845131407551121142685634031896545,2916486319865164002116104721929283187006694,6118264619320055643500967500407071060079,8813202278760687094139283147940698719,9200063723075445460281371529377163,7167652940815333539101176673708,3856051680638055674353990602,0,0,0,0,0,0,0]
def low2 := [10552456771532098624868391804,12102018798628883769112864223,9744065421520696966069556555,7223116634041426377044250374,6895097610873514970134481627,4909070565298888941358546715,3360552223627730272707533047,1872201447951429532342920000,477258164467553680391482501,5217930377775370884345187,0,0,0,0,0,0,0]
def wild3 := [290422823840383171733868588825267737,104556549467236967939969862783098951,8615779092781023033496322475186360,740149417323298731400455880320706,110174554288922265629527345659561,14431650234348764160038192267245,1353082932318988974924115129918,89235548218921603853996750192,4210730393860973503216326779,98639360416919227663982627,994746029951342778288212,696774708314431518940,364635531086552556,138270494294936,35922696850,5724551,424]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16]))))))))))))))))) by decide +kernel]
  iterate 16 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
