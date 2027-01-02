import Uniform2754ChainWarmProofTraceStream16Q17S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [647489344327012397874965491312020875040554863792241,87833745282605954456995876361222157310497025804781,2812101824225809033691668131014021073684548089313,21323351927507297001728245104976935175626336499,81694293811572789128572030371901918983129222,196213942614186013301707968563648893150250,326360273722177659225098590949942024763,396994477366356341794860289576876540,364139295691109874255845246542920,244379418296342351376602553167,0,0,0,0,0,0,0,0]
def low2 := [319369574438748158347156292,324809009866523888119032582,318640507718944304691259878,329919835382935770386592159,252545088893664170998809652,190604381533068263531747435,126016390290360412832951492,104644346399293092520165510,33197160407632577749449322,9128899751823213018412740,0,0,0,0,0,0,0,0]
def wild3 := [7289039459240165691276523482174373295,3299451302865697731777028711391161997,323796919824143364103711941461554597,32834257042242095758038931628187063,5054801544340607403021014182154528,663093730452337097969131119933624,62035764237275079128033527080043,4015672613575747104175703424663,171691816346578274305811542925,4309910724498597763291731312,46062462812453889230919673,37516432885681294460796,23490390365468050513,11105668302862744,3838247284308,915648114,134845,11]
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3

theorem rows2 : (List.range (s.q+1)).all (part s 2 w2 cached2) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17])))))))))))))))))) by decide +kernel]
  iterate 17 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt2 : (List.range (s.q+1)).map (gross (reject w3 r2) s.q) = low2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt2 : (List.range (s.q+1)).map (bill2) = wild3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  pinned (advance h2 (by decide) rows2) fineAt2 lowAt2 billAt2
#print axioms h3
