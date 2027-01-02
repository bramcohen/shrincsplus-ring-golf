import Uniform2754ChainWarmProofTraceStream32Q18S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [145159555969443784085380961024729252491554927701678493,23052242799170344512824674963813514418183761724775630,654861343699071386980948749677371517158374431066373,4517325075083548130408211021646187751848833102440,15887466907876289634904749641193111512187081055,35287304340563725868087717097708181749480749,54679754307475369744374875075122364398552,62472186322881485276293664504819757320,54339723023026343987069273964455133,35151277673327758734891949923534,0,0,0,0,0,0,0,0,0]
def low1 := [371346201975284156615038710,460485745116970661912310687,515389003668706424311932694,453918384355784056621943390,329353909903616761936178692,320218517547284138719848890,272160927997077851891031616,177297085764736256549835788,81747912255509039388521699,15038118399040812963120975,0,0,0,0,0,0,0,0,0]
def wild2 := [151449853001042224870084980011558987878,114707433328732182927864591247476397020,40086567076881589901272145527440939061,11144622982019258457819711122641417583,2180239771819679603298973530887809188,294363962776931515776849109065998354,27657124280426856599759002642476661,1793709220778571893368320395775293,76860494250600862698050019349337,1932962612879628350506708302962,20838949727255564826622366625,19140586843819572635856315,13804438609849997521619,7735849895810872461,3302489002441482,1038418005241,226833335,30760,3]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18]))))))))))))))))))) by decide +kernel]
  iterate 18 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
