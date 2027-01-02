import Uniform2754ChainWarmProofTraceStream64Q18S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 := [45080886406281415164208324439139359730061144166,6410910159794373327459014395162076056317204823,209932366421077505267664649134447167493025570,1647925591877858357522945203195700511933685,6558030712169474043844304772352438294919,16425008858286322884482914283864062036,28629789600626140072643399575032200,36716988843909672174927128632877,33866688701700236822907237240,0,0,0,0,0,0,0,0,0,0]
def low3 := [26745482135568934263036360607,28119403748975492525657408627,26899880444453286313554276891,19332583551253804577728887224,16626325619197294074566254184,9568991203036043959674060418,6337454143229202265495109013,1769851211997477512104658546,36905278908451848941492195,26191746300969156700478,0,0,0,0,0,0,0,0,0]
def wild4 := [7368885786239606332813627658940198,1919497245459749781571988435051440,113417968007001567654361019715175,5822033227710188436971536330866,750063571373625097994349901443,104512517808159157048808603173,15218382313961658897607879579,2345089613701236149962061158,61523103724411277492143430,644334018243530276877354,6662201367481338872957,6163235078538418639,4476071224166729,2525431174294,1085305268,343485,77,2,2]
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4

theorem rows3 : (List.range (s.q+1)).all (part s 3 w3 cached3) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18]))))))))))))))))))) by decide +kernel]
  iterate 18 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt3 : (List.range (s.q+1)).map (gross (reject w4 r3) s.q) = low3 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt3 : (List.range (s.q+1)).map (bill3) = wild4 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  pinned (advance h3 (by decide) rows3) fineAt3 lowAt3 billAt3
#print axioms h4
