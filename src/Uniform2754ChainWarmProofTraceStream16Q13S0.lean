import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨16,13,1,768205702724696430747035,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [78715384319142658161983339694714162618549792903521659880,33160287213952813954339298112267215879251614871243120297,1694666727438097079741042512571990005222887478158115811,37318577693553772271458841329583536888701951355719422,468863422854468780330586937980048083361796425789878,3874306546816184454397526364672369389781822191637,22553119108514481155379074346575981378110615441,95541218982976090444048947598156931283130833,297754975427190918347630661323813996240316,678502401290489225935428862813686963536,1103100922857649031289054915463160924,1214702004225692410973434051860583,813377492338744996798065957853,250422201936435857985620776]
def low0 := [0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def wild1 := [10569204589576648608307389938642214300,15966761827379867989733731787738706589,10739496105145959117101269412969513777,4238523469763281459981955688398528880,1087056206182670794163253922535886904,189143156657902433195404193910646945,22554396600643640473436698539633808,1810226620377428575025017470089595,92584174511005521155977372526613,2666202946567814271103662774644,31427192812144256273529283702,8330200946344279955383308,1327220420720934783811,96424467480547827]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12,13])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
