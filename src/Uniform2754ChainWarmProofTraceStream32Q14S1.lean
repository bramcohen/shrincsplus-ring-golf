import Uniform2754ChainWarmProofTraceStream32Q14S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [86300272929828948886084963841968872575685608587513560,12640291668360494389773102191954926235180599300667701,324531787595899257898096914526845038020741175626438,1745140714062621903887237501123005490056042734972,4596020698655015719523631882443245849362582906,7395976160033819877737279898289496807960000,8019793218599094070333529751173595067754,6161140937811904857737808053570592752,3437048411634846383570617990456897,1368785850535840250077578484110,0,0,0,0,0]
def low1 := [5419022268904149511840640,9231302689322823187177902,9044504655968439560241399,11576275627235738604460239,13068215341532919592220959,13889563340199362674563567,25632680917072977440597332,19262745103968592139159994,12270960935287615753545491,1632998754053446691786831,0,0,0,0,0]
def wild2 := [3765445510192588444645750640249656465,2757615391370709416953535451005035865,919659409740639264101771424618914820,252560541772523733828795990207395644,49273504285317095522457505948668687,6642056930435937300755295899997904,623213729976567338910262809534506,40353684057608015880023460080589,1724014857410476046263476734446,43048565059470557505530936092,453064280349000537887452238,213157467591053474581449,67381421619873727462,12853191225076151,1119180638151]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14]))))))))))))))) by decide +kernel]
  iterate 14 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
