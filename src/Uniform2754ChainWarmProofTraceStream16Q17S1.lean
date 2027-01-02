import Uniform2754ChainWarmProofTraceStream16Q17S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "+R}*8vA}EWitBDxK_1oh5t:><pkp~$PYt.`7R)Ezt-{.>rzgj})-GYt)h~&zwEs)-&[imK^=%bcQC)TSv}S+_~%;/$7rGz)OGO#cZ4d7c1#qwoXO~]uD^]s1i;g)]B=?P-1}j&c0j~-743de-fV}eKGd|_1l@>(c]~$9:+oyKV{/z}m<F9%Q;N*V~-$M+#hxJ@30<2Nf)f1ny~`h2N,(>8hl2Rb_VirI~&$i-syaYlm)c+DUES~~~~~~~~"
def low1 : List Nat := eval% b90List "$KBehk.^IPJO&f~$fTY+M+9N:KPYb~$jP8XT4Hj_#[uL~%aM;+vZ-Xrfk[S~&'.aC|>Kv0`4)a~%g`Vui;I0xc_C>~'4Nf'viF;=qy_N~%cg7Ep^-ctO?%*~$Ir53a=|[y55Uk~8fnVd}2aWHT3@~~~~~~~~"
def wild2 : List Nat := eval% b90List "0<SczI8/z*u0;uwShLkb~/ExQu^jXj1BWjT-<{Vr&~(MYB/+*1sF4e(Ho)Gh93~$ZBg0Ui71R<C$ny89jJU~?`gu`c=Iw]&/,'-Cq|_~&rjs=K?w^wR-iC4<zp3~Cj5Pk80kKLk(pVRW_C~%.FK0u``b^V/'46,hd~+534DO4/]PJOQ8SXa~5T?gs30:/Txd{XxP~4ugx6QzMmX@}BOg~$>4r^d:P*UDY]5~)T_1AR]aDV=Y~;t/}#Sa2x8~i.Q^n^:w~$MR%$+T~$fn||~zG"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
