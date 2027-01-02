import Uniform2754ChainWarmProofTraceStream64Q17S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [35820294529486556734216351797745376897940488281313290,5273096672414599257034671330631238580136538377755760,141150223900806590387487030219915395392695586737993,926300863649579681306412836296235976502541924105,3098546451993566627028160243967418185202600904,6527639206075987118852446843453687591301593,9551243992170916954715021436427743417899,10242316142229261091369631079735442149,8298889963650233753778232763275388,4970566039272801396360295979332,0,0,0,0,0,0,0,0]
def low1 := [9140340341071232534516776089,9211992177279281547032528105,8491586741118442495950327313,7801318443615083727033790514,6540144089537083707902425653,4972198948887589679675100988,3847586560559311381387086586,2324180330435612889302415915,1192245579044779155397707328,307633969341489529346791215,0,0,0,0,0,0,0,0]
def wild2 := [64593808225742782066712244603905930811,35165252969817178569992808664788582289,6343947786395265093325913565216741462,1323344376609999648949262712741815929,247487247002502163583352103770349940,33238513923607947833534473715929846,3119816960907301735809357362734941,202187937666631854884867519910095,8655323624787346080942155286984,217485436138674597205419341246,2326362865209329242418564049,1878605385983421636877832,1166552064915177888047,547090917769759515,187601973052544,44412086692,6491454,443]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17])))))))))))))))))) by decide +kernel]
  iterate 17 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
