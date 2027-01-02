import Uniform2754ChainWarmProofTraceStream64Q17S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "(&vDZ*z]Q^6}uk)83VE(3k8~cea;Gua[$M_qp$P@@`/[Ad~%$wD8{$&8Yw}8O?<s$YrN9~$ACc09[((`kD2*eLBKFKH~K(+gG}psT`y=:BsJQX6~+'WX0w$)C.hy.z}*/?~$1'OZj>eXln]qn;{.~,x*mTb11by7hEd$~~~~~~~~~~"
private def l4 : List Nat := eval% b90List "+|e9sTb+*f4w)Mw~,0X}I0Gs|_8bmx2~(N/KvykL5r@Sgj;~(]ADFoV/jOyRx9@~%aO1ZG^K9nPYEvM~%+:Vc>`z>t57OUn~V+ItH|Jm,YdLq]~$$,b]}4C;F.@@b~**a3D?DGL_o;~H<xpgpND(M~~~~~~~~"
private def z5 : List Nat := eval% b90List "ThEorVMZ=R(v7T9h~.po,Y{)i`7%gNwHX~Xr(:6oV}{HT)Dn.~*8^f6hs$i/9*8xG~%p.'LwxH){9X;w'~%..7Px3<|oFl4xz~V;tV$hOE}N'5@Y~$%,m7e0c7m1sQ#~.trSZX/:.o$?~+u}`/_{l:=7~+,XeyH;ea=~X;#AtyM.~%ux((zO~.sc1q~Ai3~_~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
