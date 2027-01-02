import Uniform2754ChainWarmProofTraceStream64Q19S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [44855026112022986139270992308539072498325717624787462,6863914954327526622569239241815590702718526442269293,193052396313507326668258886458671968073744914205849,1412239096216339425248138034593425919472180653177,5351778900017324506119138953169906391589001602,12932717481662062263445719921617452503770782,21979958743345500788955387442409377210915,27757793120482712289136039556516673242,26898079865604806174399066760564268,19447263627222183056097055261793,0,0,0,0,0,0,0,0,0,0]
def low1 := [30795915643329403967860207731,34213578914262622912162078912,27938366349727147268321105589,23432605783968560370956168907,24416666074148280452421918475,14421779521886995765303957426,9364870169863156830790542585,6771993598187123412493888103,3105778945493313836896343331,832234439662003028099717697,0,0,0,0,0,0,0,0,0,0]
def wild2 := [299523136849009689732077514839798447542,164431302037574675154017948983592749351,30404371127469041558085896874451887340,6408884085114241634346401472031123672,1199940647736528700022082812331246966,161241284237853202194459089558824847,15142974697705255558601525858418189,982104673349787828147945719641173,42099155560262219627050464461745,1060897186945132427466235359198,11489488751376618427584215864,11810287552643765654471949,9687678810073038607903,6305432643654127916,3216820799633335,1259474061018,365507503,74095,11,2]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18] ++ ([19])))))))))))))))))))) by decide +kernel]
  iterate 19 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
