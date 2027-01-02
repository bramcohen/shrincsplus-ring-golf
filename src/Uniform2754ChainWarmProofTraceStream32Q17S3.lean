import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
def s : Setup := ⟨32,17,1,6049611941341120408428180,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~)sh_rohgQmR/S~=z^?V}g%Ov8+~$Xk|*03}lOEw9~$Y:b%?c|s.0CC~2w(p@u=Of4I1~S#7UD;v=3[~$&BDohNRe~z85nVY"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "/@y{.2Ql_2^[S,.)?kgKhunk16<%^~'%2B.0^,9?,K[Fh=vOJnQa2DoXVy}~2o)pt(y@Ii('7;F7jquH<2^(iROH~9Hq,HSRPN3YLbBvv_wclP(TO?Sm~5AhifixTq4=IPzmu`NOW$7pPLV~,D?T$<`V&&7W.icZGKJMmfX#:~&`iY/<&sv/J_[|xYoEK#N7aQ~$+?+P3o'$S(AhG&TTHw4W>Q~:UVFO:uebG^vU%N3^rIh4~'.}sreB<1W{gmmsQ,|2U~Y06h[D2%:]G*O61v_K~))gYD*FB.lcj<5$F;~T@Lei]K.ssQ:Ug*~&=k/;yl@At:K75~~~~"
private def l0 : List Nat := eval% b90List "~~~~~P^ni?1*Y5D4@#~F+y5xLLDmm5WA~?7dNi|ng,$sz}~?dsgAgv=Ct<H0~%wPtt2yp|Iim.~~~~~~~~"
private def z1 : List Nat := eval% b90List "C,rliqtXy|_Xskr0EiCF~U0(DCgfPWq=1u'uVI653~F]?/68FfdfYo.jTTgKT[~2C_Xi`>y7n,7}g'Zlv+N~&sIS))d[3cqJd?frmYqc~dj#%2mCe/zuiuI>j5:2~+2%P=Vt[2M8'c85/$0N~dM*E.:#V0M@d[6NpYH~&Y%dE_BNh$1|M{&txT~.Bfwt[2>rz)$;.|3.~06Z`7_OF(q]?TkQt~i{UA>5p^SEl5ch~&Dmi^>05v8gQ[~/(rHc`(|S5'~>XkE$.t>4~P0g.+aa~Q;R_@~9Zw"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "%}bu.Nw]MsZ<R}t`oT4[;>q.<t1v~MU}{Vk,_36NAg2xye,em3qGi7ql~$1_Vc&YzY#&MGg_Yoyg}cUv:NTs~`[QjPmlA'RBYNN;#Cw`&LBD/t~5Pw<,Y+jg,2Cs,+J:BIO[8ey~&7wW=;K4IB0>4'y%IyYG,T(~H[.<Dkz37^6d0,V{EOm)g~&IGX[hQ=M=L6n{;w{Yug~9M7S5AVB_9'ESr%qen~$.Y^XL(16,w:}}bK;~~~~~~~~"
private def l1 : List Nat := eval% b90List ")G;ccz,fj+r=2@~*]B5H,K]&5'$on~*@|55RqJ^P`Sn8~,d]S<(*8z]:.DJ~,}SATm$2JIj&S$~*vb;0B'x_Y^+Q$~(,uLYP)vE_VQ$*~'t'y,3.r;6=2`}~%&M_Xq)7^e=#zh~Yb}4Xe2RymzD_~~~~~~~~"
private def z2 : List Nat := eval% b90List ")8UOO'n)B/dP7&nfRB}N~'atZ(Snx(+]pw%VtpfsS~$[8<h@jaf@R1dr_dOed)~K}ML2Ap3ky:@|#fjR&r~*mwlp%p.ws*g)nK*+NJ~$'wMn)%'4B3aYfHBB8Y~+n3&tCP/[xe{zf]W|d~VuA}N0wfupNy+=]}1~%3|_TW&ufA+5=|:Se~'rJQ.,:VO21i*|*l~'^IZo86`${r5Sq:~AecB[B|v+JLd7~$^<N&${mT,M?~),UAz;W42Z~4Xh>Q;2(~C.ctE&~H&+6~7K"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "?%99F+6p_OC$$9ac_/6w';ZFb/~&X.Y|A3?>8w(8_K[?BGs,uCfjP~.(@xNnevPPy<5k*qLCK,Gv.vT~)V,QO6PB$'50?4@J{zh2Z#SW~%1}2OITRp}Qs'Hr^FYH,C=H~KR57dz|>q1_VxhkbiamU,~(],Hq,II*e/I5,izVYKk~X5gWQ,KZ*TXHs4#o1Y~'+sVg9sPhr;1ExW^H~8|tkT)A:Zs{VL;_~~~~~~~~"
private def l2 : List Nat := eval% b90List ":oY@[_jtq6F44F~<V*?WHl?j,Hb>I~<R}@XQC;/FaOLS~5/tzv[wZ*Auk|r~3,qm#u017:I+Kr~0_#y+ytU$?#uuN~+o,YHNWbve#Zil~(JZI#tJ%f()M()~&:MT[bk@ZR+@gz~0%wp)+kMk[lfd~~~~~~~~"
private def z3 : List Nat := eval% b90List "2V(1q#2O_wmSo6Uln8y~)?9R^,mD=If'>MhQHTU~Y<}q&5'|P<(:j|`#{D~(6q3LgSDqi,37itw4<~ke;)WnwB|($v8;CBp~,<2[MG,=]}e&+U_)[~r7&B/^S3,Or4g<?G~'}|l@5)i`MR#vF/y~7(R^lq:)vdN}W6T~NW.x6EJK}/nu+#~LLp$R@=%:`U|I~%wYA/fGdPj#Z~2PHX4<YC#9~Z6c3,Npf~$`3%]Ce~&0SxF~&_W~&"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "%G/^Waa_O@&vJCKqYU'rjdTIo~As<#sa,@TM:]0)a8d'8:^+7f~{*Y@U$xZ}G8/_xeG^{E8o%a~^}lb0%(n1N#]=T'w|YzFbJ~7_h?zRU@DErsqRi't}6+g~'2w}+}7SfGF(trvL6)Q'~ZDLv+$q]UjbBU**aEc~(m{V5|T_QMA4XDK/T~Mf8D|J}/4}U265'~%A%^g6F;hVIBdi~~~~~~~~"
private def l3 : List Nat := eval% b90List "<=&xOqqLXNn.e@~>qd5#t>QT$,Gm;~<Zqg8zn$NAjwfk~4=BJOCEUj<C@@$~4V1`&|)C(X$JxJ~,%:N}&7=_Te0x7~*)/NxysFwnIiEA~%x&$>@np%Ve5wi~Lsd{UU_j]Ac40~4}z_`Gu=x@0T~~~~~~~~"
private def z4 : List Nat := eval% b90List "*8oe%=++1UH`{InJ^h~$z1NRKaM[AdMM&)K#K~.]{B:VoCnX&2,o6K{~XNL1o^apDgxUjEWR~)tU=d;YV2W,;ETAQ~tgV+G@M)t[5SS_7~*R{VI=[*)ufk1dP~QpIhkX}.c8%{J<~%>4?hMM,w`hlJd~'=4zoxGh2x]?_~&u7pZ2O@icz+~=3>?p>Bgw|~$Gpir9,7=~(:V[v?g~2F%w1~?3k~E~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end WarmCore.Intake.Light.Stream.Stream32Q17
