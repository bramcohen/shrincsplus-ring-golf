import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨16,16,1,2586557984927882803661983,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~~~$mMR=S)U?wxfs~:rzl6Ze[r0D$~P{?0W7j9r("
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "?x8RyCR>]1<AhIU<9A:So7Us@ukxg~0neufs)%|zxR=0;h^IahXH$Qq+._z~gym1(S|^tAbmT_Pdvy[4JNPua|<c~$l0NSnnnq_x<5CgQs(HsU`2eEzsl~%Uukouj?BC>.OhR^IdUyCtK(4:y~%Nl.<FijYc=mXCgZ%;toIapdPL~$h,H?1(zsywjEp[cEU?ltC</:~x_1vjPQRJ`YRC=?4u9d[A'T~FaFj'3*,bMT{S)7>%Jfpwa~/7mfH^REG>RX=o7.R:EIZ~%oG3p<+W{:<60+I7>h^#~UFkOFdP]ytw^OgSTz(~*C(5Yc+08TI]/>S;x~lZ?3&[m5bNp(UR?~(Ik'zdj|fY1*/v~~"
private def l0 : List Nat := eval% b90List "~~~~~~~~$i4Ns%yF,Nv=D~IbNpSGC8/zSZ~~~~~~~"
private def z1 : List Nat := eval% b90List ":BhDb4D@WOeai)xk6uMo~EYuk9`]UAPXZ}Mk/Ww$v~:TWbU+Y}{UVz$7#4)^`e~+tA>rA0#^&j|1XH,,d(]~%=13Kg{:KF<U[SbJVR_|~GJvvXU^c$($d>@]z}u7~'9Z>3yBo%_[;FEgmiUG~BN1O5>xtzc0Q>hFEuB~$VbvxsD3/V7agoDvMC~'(ICH,kt`Xop{SE#M~'Ak0Y/H^m|gDuElU~5Ti|/emB]U:5+=~Y=Xu$atE@XP|~$@hE(.Z0*bY~%$,1G'#Gi~$sv12^4~n:Lb"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List ".1C0FQW*=0y0uk0iL|I1TnE.s;Jr~$h4LVLUbWZo^%/=Qkh8NItS4}2wS~'MaLJRS:TnfolDiUNR`D9|YDF`y~%F:,T0hVGpNhW71x>.KP$;x?uk~[[uRGF%?%+cNdCcv>=2wz/F:~,#D|nr1S$'md4>TA.6.^RU`~}u#14)|7)j5]&<DSK5I$6~*183|u*/#|@nys=Kqj4:~J:2iE?|A}O:EhrufD*~$aj9YGs3bMrGzvO<_~~~~~~~"
private def l1 : List Nat := eval% b90List "y6|E;7.,8qret~t(g`Y*so'hiUE~$0o7><YZMgP5>H~$@pr{sa6@jtxn6~$2k/rkGoNC.B4,~$K?`O}sL_wwNMC~$fc&6'5p11X%wU~$cGLpMw7x_1VHB~y?RrvmB<fb<Ru~?FZbdb'>lsiG#~~~~~~~"
private def z2 : List Nat := eval% b90List ")m[sTYfQTGW=+OO(DSl{~)?|#vA]yM9<q#(izD+ne~%in#{._nJFFS'l#5,}BU~meEkV07A>j?c0aW}Pgy~2B1]M?Vqzeb.li'7L38~$xGbE/,T1xnt2utCUxo~45S;a>N,btb{]<[wL/~$'N`;^LTK.=QTD[pW7~'#:rh7=WB6`exqKds~+x9vL(LT3y8yY}`i~+Ng{NJAG3I2[^d?~Rk2Lg+_u>([z8~%2rA*YNbR=<i~)N,Go8D)n>~1:$VE$DM~4](*lZ~,`#F"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "$0@G(<ceIWwNjTt=.cpra3BH(Md~1GLO/C].9Ytzi%aj'W9ub80pc(~IKO|gL#rMfHk6ngGQ/X6eaB%8~;oVc?r>uO.+N'sxZ^F;'p&Z@~*XfNK$zUUb4W$#PKtJ=#gek~$Pt`i2?e*f+zkt]RygJfh{~68G)gMLF|kd+.hK6>>Sp~$l.I?y@[Fd{AHUWGBg+~/kk7z5u:a[fhR^/GP~]5OM9byg0z*+W%m~~~~~~~"
private def l2 : List Nat := eval% b90List "+x#'OH`NrWRBe7~,X}d45]L,u?Yg=~,oj%yXydFU/?gB~+=*b<QTRU:@qX,~(NuK,[LDB)T|Dt~'qLjNr%V5Hs&3?~&Iim^lk]TPNV66~%w8*q9M=OqK__)~$0u('u$y.P2dyQ~1ISQ0i]GJe:@U~~~~~~~"
private def z3 : List Nat := eval% b90List "<'(aCM'<+{alzQ=2qJh~.p<yqaQZcqm`f6]%%$y~$']AzwPRJTiu_]TBtJ/~,G7r.<My}IZ7#9i*#y~$K_V9ha/$|awA=a}Hp~4s7)QKuqY]7>vd1S>~$WPa#_A0o`egnUD`R~,+,s,|Ak:y*9*ft@~FVu[wbH27hMY38H~r).wc(&0vm/Ie=~mrz<7pqSz'tnC~'UF8)':wsrM[~6wfcf%'S$^~^#FmN^Wo~$@Z6'bj~$`o=*~|6"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "+uGZV9oW>fh.#d1:K$;,<XG9.~$9/A'V].9fCU[*{1}uc&m%*<2~&S|gL=+7'XQCBWR^nG>??F3U~%A'/$gbEQBEp#]M|5Pa?oIp~i#&_]aMUu8V>H6'Z&FM@T~1rjk6_FLP<bnQ^(OM*oz~$xtK2//2wL_<2j+V:LV~5S<y&I&1[xM(s2Tu*~$@{Fg=rO1LcBrNm4~)?|}a',m8x5b`k~~~~~~~"
private def l3 : List Nat := eval% b90List ",_VwEqPk0@u^@R~,Up2DxDulsXZD%~,|b.@v_'=+8t^:~)mmhL0bVAsKj*Y~([TY^9(,p,y|x7~'=+58>u`7:joj7~&iW_)Q:`Auwl@Y~$E$p,n,bpV/J2S~M>'iQ^G3|#]O&~FE`d=/a#LWcF~~~~~~~"
private def z4 : List Nat := eval% b90List "0F'U+X6Vz,m3(hd/MI~&CEbL#U(>}.`FQLl+W~6:]3$*jgF8d)`kg2=~$&7ma_^|>*|hLc`*c~0Azm|(6Ae?6`jTg)~$Yp7p(?CSCe9*qD>~1FfLG(j=^erg#&2~s7[}kVkg@Z67>s~&gEYL1Ob(bHpjd~*b=a'S'q:?BD7~)vfr=yq0(>zl~JTyBYqVO2P~$lNG,ba(F~(K':y6h~/9=3s~29u~."
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "m]19=HQp.MSJlW%9F/OOq(P~,|R$)2_6#skk<ZNokPMI_lt~@9>+A0Hx3LkRu?S&1tIX4u~5^VB>cQD#?,c[.Og&=@G?~(NOV|^7fHD{ed^lQ<LV6~$'jlfezOX8ypVRJnSDi~0DeM(>wE|'g?ei_t`~$4&0V_P{6C_Yi^ou~*#wcgEiqLz677E~~~~~~~~"
private def l4 : List Nat := eval% b90List ".B&_$%Q}v0*qF/~0*lhJGSO.d#9n<~+x`'U2*(^aH6j)~)/WSePT}.c2i0[~([?Tw3X2m6obS@~&pa2CTZhWb|Zy#~$zjN^^&LLSxe_y~emaz:O[UtQy9Z~`r<*h)x=,pmn~&+=>h/xh9.j~~~~~~~"
private def z5 : List Nat := eval% b90List "&0OYC/4?>}@.b[YOl~c6;%'.dc.d(07Qnv~&.5&j<BkeH*HpaDj~.*;]G.j>m)D5'n(~$2p4RUyeV#WV}6L~4M[H%fS}wbD^i/~&0fhI:e^rPB5%C~lZ:XNB+X/Cn|9~zcNZt1UfKa5X~aZq,'d(nl:p~ZRKPD4$lqO~&H,w+@P')~20v5/x+~NVS#7~|hm~$;~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List ")W90egY(2j)eqvE5(22d's~u5*E;?'6;gBI|5wMC,;/m~%TO%)xYYc/2lOc}sg7SkZ~$XMr'QpJ$49>xkI6SAyg~OuN+Elh@/=tBiAigrV~+K_/m?W9qMpZ1otu#~$.*sb.=S#H*Wi)8h~+eq95[_=5qDUad~~~~~~~~~"
private def l5 : List Nat := eval% b90List ",`w%[@=C|3Oc%_~+*F^4n34%:wjje~):R*xrh0@QTBx.~)7hdAXezR['W@_~&W%KLd{<'wamTx~%;=nn'1?&Q%[.:~ckn}dFhWn$<D+~phRzV|G*KJBY~(FK_k31xot^~<hv,%mqxO~~~~~~~"
def wild6 : List Nat := eval% b90List "Z_/NOf8bC[62x&@~/;U7G.7G2`A]11j~WRt?@QT#/2Q`s}~*H<yQ{]b/T+#j#~&a/0SH&hrSZ/ry~%<JAPRqgGv%I#9~cu>EtivArq+l?~qE%<+t/fBAh5~*db<$iIm^YR~(M787{E1Og~'vDi?uVen~?@IlvHy~$<M&UD~&oJ[~*w~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream16Q16
