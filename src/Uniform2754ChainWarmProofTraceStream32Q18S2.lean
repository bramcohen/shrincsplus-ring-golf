import Uniform2754ChainWarmProofTraceStream32Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [170729893555586228941633490430494300853499794998286,23230832388746595486865937463332976222606489375775,746326299337538360316081706671219217888650674269,5777976654125439230329874279011804598970294188,22739080131774611657023011756246121933673696,56421257327142627555454593788421766257183,97557957754144643640652033814201782139,124260062866528477501421263258928863,120333237238011388406023633510476,85750777352137429871142001222,0,0,0,0,0,0,0,0,0]
def low2 := [810127681882668888922187001,865556718127145600268109322,834227869529927015771309801,783657111190700080346038779,473250033840813006705429835,503614491727287219241804210,272602860787657853681391072,184351326040500750571642315,110943308637743664910555849,7612478448388520707450626,0,0,0,0,0,0,0,0,0]
def wild3 := [4093837188584736616547074374065684278,1781138947044498040624516324074688509,171050060213290541549202403413065616,16895389188962901196018393592498838,2576380166177842454076698679319607,337697396269042138309309339327692,31606874601586813411374732517300,2047380437887154663343129359686,87718041072375637204813821474,2207313114757725827159110598,23703541013777093923496399,21909705207065532383723,15899063906921429494,8963333146486842,3849076848581,1217286157,267418,38,2]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18]))))))))))))))))))) by decide +kernel]
  iterate 18 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
