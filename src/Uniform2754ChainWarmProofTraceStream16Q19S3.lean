import Uniform2754ChainWarmProofTraceStream16Q19S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [969112791230431007862314566563926226410159327483,144345788179940163742435590054331123915805316912,4895400505271765624177595923807581596113521355,42420052777505348102678967443063311586493844,188794587059473312388817229630534729975709,532980473165436589498046730854512256984,1054357365044088930720109855867750705,1545562500206106853970248247006740,1733050356666024973633510826266,1373550085838783977485218629,0,0,0,0,0,0,0,0,0,0]
def low3 := [1550942352332245773519427325,1564455591764695401681671788,1158525056136233051859094967,1066766864210916092290551825,982708278510384692840627257,766117246776532580810851224,376364535557386654247290027,315337268811960440942353269,97555665949492269847139745,1071044244041522725736058,0,0,0,0,0,0,0,0,0,0]
def wild4 := [225473184750369472792496959808000058,63481888183737952655394725913808023,4061186151039034604936986842671218,238924996664784956744954079855880,31614733073887599183060588859983,4102999971860409627429254378436,384092220803766843881437600499,25170769565494414467124718449,1161602494246334153395618826,27822661469780846553291107,289980078871553422746853,300938884021240664075,249157528232513295,163646310942517,84230170586,33266094,9738,3,2,2]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18] ++ ([19])))))))))))))))))))) by decide +kernel]
  iterate 19 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
