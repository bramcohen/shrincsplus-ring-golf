import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨64,12,1,42623992103307373963026511,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,704765918046469498568049,3728323533815017401578]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [11038513126792135117211578816784492953836277957931483573,2353133053043086400550681728784241036125490122235632815,57986499930097356619426021960591730109826674093728930,365326287477465428057855246620133717345234153109261,1134267492385091140947043140854720583148910272992,2182182245542329630568683964014458163758026062,2852006034822323088977912198509613541622908,2629608853238839390720010462756175921306,1723961077753363925276393864272182439,790505530180169420308467790237792,241891518682565466473835082969,43788373728527065258480651,0]
def low0 := [0,0,0,0,0,0,0,0,66375606699753883046990175,473766066571972790773392,0,0,0]
def wild1 := [2925550775057213221112311410639408161,4025503346305349842581479748857354657,2464196469811412140164635195818000043,884131935324595249940506419055107200,206277053321611600127050476994236987,32821626228842969183180531199096232,3626088848224559087863794495549965,275875681257820134590556878760189,13793696153587313848576290194931,400645687215676153057457962761,4861339210836039652396190784,1108048947654648644349378,113080993746797216400]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12]))))))) by decide +kernel]
  iterate 6 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11] ++ ([12])))) by decide +kernel]
  iterate 3 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
