import Uniform2754ChainWarmProofTraceStream64Q15S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "&/+P{SLW+#;?xIV_;x^r}Q{~I'Q9#:0{jg:*r['GLqt)e1~$1N*,)<F'IY,FVu4c>Iz?l~`kTXvIT'E@hM|&nxs0n/~50LbcC)$4.s$2aMI'^v~&$`_u<EFhc(I3sYsXs~D/f68vk?()<2?6jS~%WCq?OyG?+^|YDI~~~~~~~~"
private def l4 : List Nat := eval% b90List "%pWVBg5dbT|9S2>~%T5[2w@Z*ppmt$7~%miS^;*p3(QnpVI~%7g?IE:fsC@]hv5~$R_Oc`)yO/8f6br~`;/{N)r#B`)rs?~8@3h]M(4f[ADK]~9gm`VjXH}hj{H~$EWs>Mnx1p*l~(Wfm7iRTp@~~~~~~"
private def z5 : List Nat := eval% b90List ")Q[a:6AAnK3.0[Zk~$H@fR#]6X)`feN1:~+es{h?TpPb1D&#R~%I7RF*j,hL5Q'C:~$TNbWPqlsB`0#81~`OdzLUeU@g{W2h~8B+Q&%#aBg2xys~9rq=wK')*3ypp~$pS`[%`FzKio~$,nDwGR64FN~|od:.Hbsr~'YOJqd;@~3EK_&}~Ft8+~T7~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
