import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,13,1,1550109641706555465193274,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~,fd7yPdgFLHu"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "(bbrzvi)&g)Fwc%pM,I0`%x@GQ?<-~$inW0dUM(N)86r2;xO8u^Zt+U<5ep~(b$(8v]5M_A0GHwNNS5)$Aw?Lbj{~)FH9Y%60?-Rh(TfZ;zM>l0]r*vs~&mUCLM:TxMN8x`drUU:E(6NC;4~$LBh|ow[igt:UMNECW[:a/|_U~Eyo'oOO2-c>VBP/jaHahPlP~)eGEJ}.{IPjUA?E*onZ0F<~yGWtM^6L;w6cI$CD+UD]~+k/U,#f-VQncB-}*>+<~^$3#G$Z[4]>BXwqPM~%s(yRJnE%?k:%Fz]~*m$@Nv`ce{,V6M~"
def low0 : List Nat := eval% b90List "~~~~~~~~~%|s8#i<cc^BHT~~~~"
def wild1 : List Nat := eval% b90List "LiYeb@{MKAs]Ph<O:i(~ebGRxZL|v1ZNW#Ul|wp~Q+Sfl9+e#`'I2)QgtMO~6$Y+5MX-n-q|kP(zZ{W~(-Qjyj$S%Sgr$G=P#^1~xYB%p]nHnIv1?uN,F8~-hjX1L80V+Iv|x386v~x1R(V>GR@lS0#vRS2~'el-C620UL|SSE17D~0YRY61VoYUh_XpXw~2qA$qao(M/h_*Jq~KRM.Yb''fy@w^~atc1frO>XK]~Mm3:`>^Q3"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
