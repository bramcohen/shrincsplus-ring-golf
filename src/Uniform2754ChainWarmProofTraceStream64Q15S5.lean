import Uniform2754ChainWarmProofTraceStream64Q15S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [23398751077678789979452646332700914649740,3124623812846822066069696855222905263479,97244806243304158148648890627283201960,640278699652438428995808350049903823,2071482119298241266857522481786298,4116183161821551492603535145868,5111643865250955488504285063,0,0,0,0,0,0,0,0,0]
def low5 := [5562702628632154035434518701,6394244879962054018554571766,4255842370518923964003310035,2870782290698810928467382862,1620385834663435136643001782,403057759553849777408468797,5438889872637569473201317,5260186670822779436535,3744862090029060475,1916823548682852,0,0,0,0,0,0]
def wild6 := [9189974911268529215762590766,7647267388804230187587673440,4373741003737801613522241826,2877053028143575293869651362,1620625131265436035973537420,403066893393129333510881474,5439403252777759997954566,5290448189596556209805,5024138358699446619,33834272853483113,337804450418703,198848416712,83909974,24043,6,2]
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6

theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15])))))))))))))))) by decide +kernel]
  iterate 15 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
