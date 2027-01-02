import Uniform2754ChainWarmProofTraceStream32Q15S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "$X[5&C{kTWguv;hV*uxFgkXv<~6u(lz*8R%'VDP{*FAU#77w.F~XKk/3&jiGCn8y%P,|pcj6nk~CC{XH7Z$]N@]quOa].Ov0k~,98awUY:fT{K3M,:b5H0j~$`}$(pe4e,bDxVXIuy5|~6Bhqnc|svIY[OA^R^P~$[#P;BW6`L{}0&OcY~,BPshJ`q*dd|Y1{~@.(}Xd}bNM:;/~~~~~~"
private def l3 : List Nat := eval% b90List "+_UJhx}r?<Q2A=~+R{_e>gAOYQ'DC~*D&2*=un/F#N(M~+@e^thOSmGaH=B~(aS+ar@yCB2bY2~(%D&`Z)?hr3uyq~%z3{fn#SU]{nS:~$OInS7q@U.:;x{~;LR5Tw:Y]a$Po~%koO>[DO2:St~~~~~~"
private def z4 : List Nat := eval% b90List "$&**}0id3Hw)IRFo(S~<6o[tB}M^J/`8;y[/~$J_(^K3s.oCKv3Cg_~)u2Hk4TtSq8[=th3~vG:'c1p+0eUtwYw~.]O/WAC9I/#DeI)~$$z<9,wH7:t1JpE~*4#,DkKv9PG*{L~Q)|8pki'G9{3I~VoX4W^F;Z=RE~Q:$<RLY]>51~%E1{2A61)x~*xHdF)VU~6%d,=4~<x/E~3s"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "0<CTjA$`iqIiNU4(uhR&0`K~$]rfZiHaY_HE{T1.,i9Ubvu~'S{PMIoC(PKt1Fs7^`r>x$~%_1''1rus*g%qs76Qby`W~hmAw8XmsV{/WZ<>{y3t~/zk.cVz.?dM<y;N[Cn~$JX;oldfdQQeSqW|*~.wn;`.6cNU&N6Gc~J+0{y*h>($Y*R~~~~~~~"
private def l4 : List Nat := eval% b90List "+P|pp+JV,r.z*0~+T4g(f.A=X/M.q~,]`Z4^@_Dlp{;]~)]m,]IO1w2QTsF~'{dPWUMy7;y<N:~&#H9xwEbn+0Dvj~$gm'@j^V^e)I_l~/1&HZ00Ver>nE~(L&2C($8o&+k~:+^`#X3PFz~~~~~~"
private def z5 : List Nat := eval% b90List ":&l'Cs>mf32hmxjf~'j#IX]5/d^+I?lQ'~8mmD?9[1jXMVR9o~kgX7}:o{_9)dFo~0&fQB1Ujew16lN~&v@33l4WONWGVw~$oD{[O+pP),'oa~/]VuG$WZV#Fbl~*?MRf<On+O{'~'Ej4}mLxCbe~&tE(G+_Wz4~60qK))Q5~a^,QEY~$T[%f~%00~&"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "$(itZ#M77:nzns}3NeLClq~0`#dT`O?H^4lkQuAOB@v:~G*c.p2.JDy32_)[@*Xx6~8W'&REv&Gj,)5*;()|5~(wWEqcA5H8_+j2<ne,~$'FnmM+Jc%6yLSo;l~/6OuD[%Hkbrnh?Q~oqs76dn:6F,Vl~~~~~~~~"
private def l5 : List Nat := eval% b90List ",Z#z?JzT<DET,u~.Y$oyF_OLRQkv3~*k}c?$lp/kG:aS~'fVPnr(c#2b?Cf~&P:Y+ih?Gfa`F+~$z/MPD+p[c^(]:~1x.3)DkVrGfmu~*O$uKv;%>p2*~N7*Z0agsQf~$w77B>:@7~~~~~~"
def wild6 : List Nat := eval% b90List "'7?RvQU.XM/xoW1~yX=b|6lzK;zG6j~/7AEYdBnkr_/Ll~'n}VW19A4ZK>Mw~&PwtXzG^:65dRv~$wild6[E7mW_Z<.=<~1xinJOl8tf3;g~*RlnhI]Tvs$j~]X}kWC>&yr~EsaTBC0/%~B,S>p9}8~$WF7a+D~(<:8R~/{(~6~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream32Q15
