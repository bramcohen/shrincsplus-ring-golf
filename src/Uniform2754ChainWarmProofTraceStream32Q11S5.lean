import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨32,11,1,1202124279565404851607556,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List ")66yM/Zz6v04%sS&aqUH$E_OQvoY,~$is>9X>4J2ikwdVSF=1NE;83;R/X=~(/&bVZ4hs'%J;JjQP(KixfhXV#Z0~'kVS8BBWs8|QiQz@)Y:9szB9B#m~%=pS`b68L}<Zw3P>*.p&>$xSME~a?0bW$y,WW(S4&8[NRY|D}Vo~/y%'v)[ZoaS0n,:(;U$mVAb~$[o.OFIRoK9ip2v$0U}i6B~1Of@wyVCc#,UP0.@(C8t~nH]|/X(/Ut<@d}{*IY~%`+Q|@ApaO&o]oe|}~&sDEyb&jyTsE=tS"
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "%JBEK{g5v8F[lzE{dEm~&l@74pk)_CFJaMAN(ca~%_+RGd[6CJfoi1]]vd$~$*tgb/dV4YNnh?4oD3d~=xM|,)w,eQ2?{9>3Y/~'f{bU+0^C+{;#:G$6e~YHn_m_Z3b1RU?<2O<~'Zacs[^urB?rN|qQ/~:x5oZic:rSk3$[pG~e`f'Rzh89)dxR^A~nNmA3o#5nreAl4~cf^vhQxR/A%'"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "$8?ejJn7pUA'90,]ye_0)ICXtK:R~2sk<G=FAYc'|9XOu/iU.AyO6Irl~By7ZYCN<z/{rbj[%i^ImJaeb,5~/Oumnl|Ega(hqqWPx]cRMIHHL~$}WS=Se9IA0Zpi*L2GQ<#9l^~6%/V+;=<UsgPFF2`TlstID~$32ijGH}}zr8ak=',,20p~'O+oL8=HM[@GENp6p1p~/G2}&d3zW/a,^OuLD~6BW;p8zfjJ?(@:J~~"
private def l1 : List Nat := eval% b90List "~~~~~~~~+rX>ATao(x_`K~$jeq3r8gKt6Z^~~"
private def z2 : List Nat := eval% b90List "G}?dP*J;Tdb0ag$Sf}~=Fp`]fUVPu;'vf4m/|~+#^H1<S4nO>UM^HC'0~%2^CX]CW2]+6=Yd%wt~IM*<35z<Q0_cz=d*E~(&bp#MZ)p/80[2o?R~N'%YD(tM#@w4W9du~%dy'0VMPo$}VX?UC~.?_a<`@ORB,C'Nd~:kj$ANFw@x98UO~8wr=QMi2>e;Ms~8$zIG^jkkv7"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "+sl<'r|sHb/i>%po+SRbZ[AR(6~|B}2))`7^x73xP3$1bNT_hD5&~%H2,%tysMi/&o=_gAZ$eb]pI7~$#q]vc)[)VG*ty:[v'VZ)g1y~5SI>,w#XPq;f8p@zT]F.2%~$}[XpqA/6c40j;2l:tFi.~0vmRDpd,3;78Dd.6@Ui~[FTpoNtvtt^Vp#B7i~$iCR#Z>IIsiQY2m=~&1SC{NW*^N&Is|~~"
private def l2 : List Nat := eval% b90List ")D$;LwGcN=aZT~*&d{]?M+L*EJZ~)+t8&n2(|w8}X~/knf?+rm;UbEO~2uhj7:dq,ax@|~RPB9,YcYcbZ84~y[C<A:l`|IfA#~A<{$h)VZv${#u~0T`y3f$$3eg=8~?K88,Vh&dT&1~~"
private def z3 : List Nat := eval% b90List "hGL&2Wxd(#U}GoHsE~@/8}vmtX3{u%OHY1F~%MjouJhAI}h9Iq}d%~8#74O<E$QV3F(W4'~&&:sKy_HlL|=faX0~GKA/&y1migE+Ix@~&@Nwku${>UOM(E;~7BX3df.OILlpDB~ySfG{S%>T%9w`~%+0@4i;P,+@S/~$]bORpbN;}{>~$WMIu8r#mL"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "Y]qe2s7:{3C)B'Hrtw81e0NK~)Et#o(+Nd.@oqG].y4jNJ%'p~4:TSycR.sdhKDq,B7j^b?CI~*,ruf<?Ev.uj5dkp{{@rK;~$KEjI3(2ziLN'gBU.5`gC~32*BTSj]_UNJ|$hq4(;~$0Xk8M^nv6lb&[/Y2?~((;tXxM`m]h'v^x,~2c12FHFS2vo9qq~~~"
private def l3 : List Nat := eval% b90List "`1@p{+kQTOkN6~zg46?K_peuz,G~$)74&seS+Z_tKC~%,+QW_U9[e/$TV~$lc:F785^.N;aX~$%+h%cQjyC0iN}~d;T|Tknqh7_h.~:^G10cCJ,xjKv~whYcxxQD%y33~$`oDVh1oy#.~~"
private def z4 : List Nat := eval% b90List "@2II1u55{K,q$%Q6~)xQ@%OLK8fUQL<Rt~F5G_fdsw*tmKeyl~$hs2LX2nr4%(^hi~:[wVpvU/nTockx~&f`]h,n@3QdJQg~zm;%^b#.xltu1~<+u2$El,X_j;k~};c;ZP}R#=*k~1l^Gv[f(i@3~/0(&#*AH^+~.hs0x++u"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "&w<4Y'S#KF3LoKz|GN_?;Em~MkoJoa:JMCDXrySs|L(b(_~$5Y/)*0n4qc$T5D76<.w{[~QTqC+aa,M0xyK0IL0eL7~+}k]g*8t_c6Cr(JURcS~$%|H>fq5&?1pi<=I,J~)fLEl_n?P)b>b16F~@iJ.Dmb^YBW6S/~~~~"
private def l4 : List Nat := eval% b90List "&At;X;gV>Y4]F4~&m5#AikOlj$`cL~%(pq_zJkNA3wIy~$}YhDh4jti]ane~$>pe@;2C[=A{0[~i_&D:8(J=$vak~;a`GG.<mV%?L^~%4J5IMe=icqU'~):@Ds^I2_Z^~/<f[gfjKA~~"
private def z5 : List Nat := eval% b90List "(m#4Yzo;FzsWqOy~$4yp/^sP;tPQ</O~)efiYD_g5?6g'3~%1D83|jdz1#:|{~$@H/:lZk)fb71*~ipfb+m;U=AM%)~;c?}yjsrbL?,?~%4S_5`4U/Vy]J~)_.p{N(FY`W~$$5IER*>,_~mL_O0Ngx~jyvLce"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "=ef2?6mtJJzuT,5lT<{H=~&*M[W?IGJ+7?p.pX_#lrg~*rcj'@thgn<TI'F,Zfh;~&ESh`_6)wQP(@PwRf&Z~`YXQ/ap*T_$>9hen4~)r`Y,+IPsxa/+1m7~PbeeJigLSLZmav~~~~~"
private def l5 : List Nat := eval% b90List "&CVwa^jsz{H{z&~&EodKAGJ$R2VSy~%PbuAH&gE`bcd;~$R2:MJ|VW2#<.+~shNd%M{b*g1J.~Fx+OWX5q}h1Cp~&A,PDr|$2j*|U~2G+&^/uzU:{~M606]bAN*~oE$'FFp~~"
def wild6 : List Nat := eval% b90List "'r*$nIE@+ll<J5~&vHBB}|Mt$(bt_~%UO{BjvBYler3V~$RJZWN$`<iqXI2~siJJ}_&+=P}hI~Fx/I7AQK&}0&V~&A,^$/FuvV=}}~2GlAy`iWW4g~Oq'Dgp27;~)`f/bV;Y~(Cjx,.R~(3Gx)"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream32Q11
