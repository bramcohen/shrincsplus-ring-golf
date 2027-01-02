import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
def s : Setup := ⟨32,14,1,1973034496424497208821206,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~(EJK5B#+EH*$}~$f5GT+:`3NC2u~$y}dBSL8b/1"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "+[wl0;<sXFJasMg/gTWu*Q'^bsfTL~%kM%GRz[zWAB]I+{zNiQvFptP.'PM~,7@mCx+}P.67IYp=|rWqE>N|bVp;~/%^<z++tEVerH2iI{vfob?R@ly7~*/'5$Y[7GtTSn)7TYtA#CTuwkl~%|XqkTasK{2?whNd/{W*n&'lr~sOs`2^yAI}ES@fXy{Yur(uN~5'dFPI;]<&T8+_()Q;&V2G~%inh]b?IP7oeCOl#b(h*u~B/WjMs/hD=(ZHyI*9Yg~%ezWDZ1q&DU&?tAZy*~3t67sn}ZR#16K9d.~d3H>Vknw.S(ABd~~"
private def l0 : List Nat := eval% b90List "~~~~~~~~%ML5%:U:NoF^i~>I}Ss/f7QB2W~~~~~"
private def z1 : List Nat := eval% b90List "$r$l|n6e%qi;_ckWK'BZ~%xO0#PB;7IC(#wbISa;:~%(hiKGW<%PAvL_;HlHEo~px;Ge3{OH5,^4&(mZ.F~8M9VWZy&#YjwtJF*=Ek~&i/*ZUPJY([PgnhoCZS~Nd8^n@(FKPbg*{aZUD~&dq1*7oU?5V}r:*.np~6^:sMzD.[Ly3)=fgg~Y5K$)4#n5^eG/Kb&~bcpq:yo$BmZtL)6~%=_8yJ.j6=Le)P~(*+(*.[l4}hw~)m64^<6HmC~'3GBO,*n"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "%#Y'kGcMDiKHn6s$|f)3YhO3:SD#~>2/J)PoPWHJ:mM.KJpD'IYjz.nG~`in0:LFE''mrD(QF*xT}h=1/+%~@Z#}2E>O:j.Et3En6'6a#B$x6~)chu*E@w6tBYfXdb;LJai?s6~zMar8NG{(6$|dKHsYo,MA1~+:+VvRCc*hp|;a]n'+D>L~V51lM}>zuTDH*b{ik>*~%OkN*0PFXruC6?Z@mX~*q^)JI/sXMnf<RX[~~~~~"
private def l1 : List Nat := eval% b90List "9xaJYtr51j/2=~IEFT0l6i.oJ)1~H[)vGH$6gf=>b~RrD}:u5qUt/[S~Xu{Yt[:iUQ[7]~]8x>:.%lBV;)<~$2jIvrTA4>p5bY~r}+[75{n+7X'#~UabYC*Ab=kM84~)ZJFN|I>F#805~~~~~"
private def z2 : List Nat := eval% b90List "Ba16O#U^J?rN],>;/dl~:MI5FXT}/Wi>QaBhJO|~*OlEk5T%@@|B(A^jum8~%(.`6e#16a%W:bAVp&2~GeYz61vGr8YK_ga^}v~'mZ?<p;My?g^_*Gw8P~L76O{O2g?'OX4'3a@~%YhF2kgOfi%.&M*q}~,u6zI{6<#ZW3M|D$~:#BLyO(DuW<7+%q~8ZB8&yP6fz]W$G~ql{lJvAJLRAa~%2@cVqxoi|2~&;XRh/%xu~%:Ih)]$"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "4?nwN<ZVw(AW[{n#iv+P_t&]1a~$}1*]ZtCK4u$$>1t/Pbm}O{?M.~(:.Er8JNy;k{63/2w{rx_rG9#~%nl.ZbO'Y(1[})5OW9E2U<i;~g4}Br0?r)e)lK/{pyL$lBn~.ZG1>1|z12oTOHEN`Vjw1~$0tKRL`>J`*j.h#O0K<)~*jSUitqSJiONnEOkF[~JDNj:R}7Zdj;YD$l~$Q,Yx|g{Ubb328;~~~~~"
private def l2 : List Nat := eval% b90List ")^]O1{P#}P+s/f~*?)|760uhaHXRp~)s|[c4m;I|a17>~''@;8fUl{S5;rG~&gy3de{8:bMLeZ~&]fQ;oXyTkG]ud~%Htj1QFRCSZLSJ~$J$%k$KR=T,ePc~Lce#y6WqKt{P8~&IoQO4&re&}D@~~~~~"
private def z3 : List Nat := eval% b90List "f+c`5Mbx<{XG%nt5B=~?g>AvjckE<HwvebH<E~%Sz|'zn,aSL(ms*A:4~9G(<c,IuM}g7Ktt.E~&:w4,dZcF;ew9:SrE~J$upJ]Tq5/opq<&&~&UH@f:,P?|O:TS@&~8N3Z(PviG/MP#Sy~s/GDN5r:]{g](v~${dEG#4qr}|)NV~$m;AJ&T9D2F`)~)l7Ss+N=Z$,~50m+?og*q~>)mCbe_~6,/<1"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end WarmCore.Intake.Light.Stream.Stream32Q14
