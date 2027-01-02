import Uniform2754ChainWarmProofTraceStream16Q15S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [462966368839250414498263229339282527201142989157345,59604043353732487650317939724292066367515088025778,1834088980327015946302301228475078206989429768600,12319028517534236648106053666678356625428093049,40948461849825486989451131309401420563938174,83937251329757762665084713319666144791951,117131984907517055095754081709828968343,117236931968930915466361265575759913,86495242080964468141643597289658,45906302724356547917414818088,0,0,0,0,0,0]
def low2 := [132557952454987407196765735,135081135336083118542633285,103176684184835752725460919,75578284572092438661373862,96111323257837997865888935,66230767973270123619481634,39343033979214019835014372,25807317782734988639144469,15902738758751117745939571,2075356853075674383858676,0,0,0,0,0,0]
def wild3 := [1093274422868238675596745248860572120,491269156207712107496701929898591995,47085729697549449152852228175822296,4672847845251686666604313510421528,718402329121830527237935591886322,94252145704756816023587829998364,8812838731059279799008303975490,569979355182248090022040067197,24341024665089145810451854940,609241831019127532305176955,6424014928754242254705977,3784019375790015042859,1597922795323344345,458201282776598,79986488319,6421435]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15])))))))))))))))) by decide +kernel]
  iterate 15 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
