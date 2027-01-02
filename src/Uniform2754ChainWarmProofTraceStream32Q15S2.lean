import Uniform2754ChainWarmProofTraceStream32Q15S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 := [105791983170820729228820152306189379298017533734643,13293558276226948289527353139647651458805775604128,402481462370623916127693018860242198607351357098,2611361522578853740939655539466978328691580497,8362495269660588768171062376264194817251218,16497994893260233323453563070483356219360,22147647992436529138573616158814308938,21320119507796034177752203845307412,15127112101631723920015383652538,7724198285194571797030367286,0,0,0,0,0,0]
def low2 := [184487506753737641791608162,167955887670294050673127476,145061014783581827939072970,191524670840109911330767701,122803296604501662930434896,100569197366627149278560123,62764614653688416772036044,36366844686676257366983405,17679831575844027691011516,2647914613398266468194988,0,0,0,0,0,0]
def wild3 := [269923053186016096286946383359555216,115696333248894191752920440360598874,10722142822171985833822144725486367,1026906362658912971489901818684410,156455219611512455810100530689955,20516406722728983430200226665412,1918837788715016689548016607489,124163919328820715416075956597,5317170633606270089578298461,134981206528606087496982535,1400398004092387800745571,823499911681990020228,347162937247103880,99380852189361,17319405097,1388096]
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
