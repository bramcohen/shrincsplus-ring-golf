import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def s : Setup := ⟨32,16,1,3914122112914903339345742,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 := [0,0,0,0,0,0,0,0,0,0,0,858510567672817704592877,3112409129530601792292159,1548138095364706359369908,7310521318176545475923,1938346057248108977,240408766117331]
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 := [39796007149202670555529874711923514930732883820015820929,13741018637688818016760927831665570075937923542468600957,549657745845155911862338321537701181138805447737713638,8416089861010915587693164808028790962174769281185792,71432987730311454280068917082668547136429108503045,401235015382402910777137957919893390837424696126,1623099405455874949335844493577975916303015008,4941995559030169473508361111790460358903941,11593538243515516065694960629924601556508,21178622925061597905728858586928967767,30159502361267782399899818036142843,33222343767534050286101673023716,27800406184394644753332402646,15563456632262028609736979,0,0,0]
def low0 := [0,0,0,0,0,0,0,3554590526338012463544544,778160674582887955446112,87403638915859699162000,0,0,0,0,0,0,0]
def wild1 := [145973062595538279257987723653780731624,230376530137227944294326903997604949952,162248373637274103338326975572472805660,67196334489541707899130676828591323000,18150341737411870609273627820786298679,3347869561443888718321586790298525482,427780151893361289455139537449656772,37345310174671850586591655192329153,2112538765564025993165607083100777,68116420376776818582498565101400,898249833556403604609936279441,552713619044835830931638246,254346477354778234049114,84888267971310407002,19426761718774589,2729147629518,177598517]
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1

theorem rows0 : (List.range (s.q+1)).all (part s 0 w0 cached0) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14] ++ ([15] ++ ([16]))))))))))))))))) by decide +kernel]
  iterate 16 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt0 : (List.range (s.q+1)).map (gross (reject w1 r0) s.q) = low0 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt0 : (List.range (s.q+1)).map (bill0) = wild1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14,15] ++ ([16]))))))))) by decide +kernel]
  iterate 8 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  pinned (advance h0 (by decide) rows0) fineAt0 lowAt0 billAt0
#print axioms h1
