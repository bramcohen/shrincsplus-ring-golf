import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨16,15,1,1615475705646789592847409,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,926892785358992689992424,3971661658428040145418]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [97206986845096489034440419071519629105677634680537467991,43488110612515117799450952057037491038571007146288786458,2442444371822578648777111913217033136356233205405888504,61746924114244185590351064034901845370398385444151264,917506551199765465335648732548774074937697625311547,9190266744456447489206823149430284854097339436537,66529333051578793549306480843049261611605035645,361108597805931208410055594449237767462560192,1496844348061086416728185703476779003626987,4766558311230796623592996718188668009840,11607853641453019891091615006332749175,21280164496624103270281660910894602,28473394380679746520539287144573,26279752631934347087765826157,14045386614867979485197658,0]
def low0 := [0,0,0,0,0,0,0,0,0,763636424787879757859419,0,0,0,0,0,0]
def wild1 := [96105125345921873315834483202871464196,144768576193443603525447759210429090936,97233044869247735578600004879405407852,38369517972065240102406582574742891315,9851582257921038557951997840341518307,1717983097513433612013835817186442597,205532894371293640076671606616998105,16566484619242600021655283579916654,851796572370562212767354035433282,24697645820993577117789248109697,294651875092000239466043062849,126752982330067239329931932,39274216111151090477255,8305283913604770643,1075085600942908,64386818111]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15])))))))))))))))) by decide +kernel]
  iterate 15 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
