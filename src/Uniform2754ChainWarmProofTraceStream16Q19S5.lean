import Uniform2754ChainWarmProofTraceStream16Q19S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [1257874600711413721738093471313846381950261,184211771787455104046582512781364253705069,6155602446617733009288368486856620273648,50737366014529742489247948567083207069,213549196618136439073091463868703930,568801367297053050900975766806301,1059977955354647363188688262683,1370887466330700178286157795,0,0,0,0,0,0,0,0,0,0,0,0]
def low5 := [1437460467439199953933273724,1531816123500124911797642911,1033033422484421571556987853,830131729715202716676241904,536473625806109356857649444,342876260478173712761284543,100926327875451362425231083,1644296489574456368975207,1735067476287879914335,1349479778316767208,0,0,0,0,0,0,0,0,0,0]
def wild6 := [1766038468511194636893534953157,385480898852823118493836210293,19465966743189599079204367192,1335276149022081346775824429,577605093113487762714646653,347984786729079993767262035,101403158889763195699072913,1675188862945384543464645,3058173148988601549463,34633706722595346452,360884749470795730,373697932861562,308711765535,202309890,103898,42,2,2,2,2]
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6

theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16] ++ ([17] ++ ([18] ++ ([19])))))))))))))))))))) by decide +kernel]
  iterate 19 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16,17] ++ ([18,19])))))))))) by decide +kernel]
  iterate 9 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
