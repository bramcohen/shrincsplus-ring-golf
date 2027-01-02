import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
def s : Setup := ⟨16,17,1,4400205352908925007059617,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~~~Za4C|YI@Pz<W~%49R^A?;sK5je~+WRPX=$[{_J~3p=FDXW0("
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "BTsEQBb^_]A3S:UCJ6Gm(t7IPhra/~2DwUJNMVG[U9Pwe)C$?RmM6imHwk`~s/Zj88_Q=sJr{B<bId6bC.bMS9@q~%7mY%`l]e_@tPD>KzupA>=h?;Wf2~&F=9Op8/b8rQYH^xliTY>yE3v#W~&T(IhRK{Ojb>W/{|&DJzK2k[VV~%eK+XiIOQ<B[?|C`7itK$soGk~$Yb'Yp%Mq}8*:D:@SU`NzVfq~f^k.Gm'_TdF$xQ1=t5_c4F~;sIlWD<i@H7wLR>5AZ$0*~)tHqts07P+iIWU_$L'_|~$V{]B&8`MGH:zpx9&hp~<|GC@14R%1*;8k1&S~&I4J`Sx+JKr;@)6o~Bn9i18]M=^&o10~~~"
private def l0 : List Nat := eval% b90List "~~~~~~~~.csUq1xx+%t/S~)lNNt?3oAj(,>~~~~~~~~"
private def z1 : List Nat := eval% b90List "X4Kjy*iG0j,n`DtB|$Sa~sC|iNtFt(8BSZ'uIkHh+~XQOHc}wYw3vt.fZnuj6^~8bfbx:kYo1$)UZn.Q1FU~(?_T4;U@'%%)x0p_Tu:}~wLi:|>q^CeNOMY5aTEE~,s*Lw=q^oFb{PHL@CFS~l#l/>tO+(i_L7iWUhv~&_|tr(z.Sr}qtIz_;A~,P?Raq[xMa99Otp&S~.4mEn6h==Eg1&<w0~SdB't29%A>RW9d~$xD0UrIQCMxA>~(>v,h[WBE>C~._<7U9jU,~2ok00Dq~0mcq`~(3g"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "/SsOo.8=OGBnEDYvw[/NkiV7=7]n~%&@s7Mxs7D%iI6D<mQt>eu7+dkSd~(>y,H|0/oBA:VCr86kj.<S#%&Bd~%}vQ7{]C7%jzk*JkBtcjv96JkJ~orW48yj<tpDpz6o]:E.@Bg9z~1)SrCv7MXhl3wsI5sxUhB_T~$WDWY,YNys/ic|b9}/Y@'5~0F=__2KKrc+e$1s_giNv~nMU{BiU#TX/=8+`hg)~&ZC^fe<fJ1^@7x:eI~~~~~~~~"
private def l1 : List Nat := eval% b90List "$a'|{wB`lzsC<R~%$$7Cqjl}Dy)Bm~%(SDYWq4$?(8wg~&,.EqmstNh<MYE~&RM6Flf[[F'^sa~&46caU^UpV|?dS~'p^i:D4oV=5*x/~&/e0i0qm%iCk28~$_C}gZEOVvM<]$~<qfnn{X+oBgY$~~~~~~~~"
private def z2 : List Nat := eval% b90List "4Irb'V5r$[d_E|]vG)Uv~3@@%x7/6V9SV{zr#LxP}~)iBGb$53lF7nOKr[@hB/~$}f9br65d(Pb`40C][4o~G(Z/U^C*MI;Wr0U;L1]~'fgZoyF#TKr7[6=(x:H~K]cl/EoeS%s6`>=wA2~%VqL7DZYm;*kE&dCQO~,lrMQ6's=OIJ&B;iQ~9w{rz=*:T0O'Uzm`~8xeH1J^mn'y]K9?~$Q$?NFYz%{dfj|~*HDA2p#{Q;UN~?RYnN>6I,s~ogu_USMg~$W034fb~$n3zV~|E"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "$B:oZ%Tj<M8(uB8Lq_.7eXf_h75~43kwLbAkDGt0beVg)sc206_?j;~R+Zon<Pwp+WK|2`YWsO=fnTBQ~C,b{le:zvul?'Ez?+&*@0YLS~.Z(eMH.cN:mo_?N;[Fk(iY;~%;lUBDixefYY^[N+5mVx4^~ArgVV)=ai#p](0_FkV@m~&8oyN)m>X.mE@?5@`iO~;P?3`CD_$72qeBk(T~$Gv3l*cnZ_:@.>8H~~~~~~~~"
private def l2 : List Nat := eval% b90List "2S&z7$bzPT_xtv~2j(}>Yup&:I8Fe~2P+9}:<G,AcjFh~3#hZon4tj75#LX~/OOV2'<#LFqda)~+`c|7SVw(;8MR{~(f6Nc#ZX}*zUnX~'ha@dI/6sZEoVb~$QH5@Vl}:aPxHI~HzOMygx/M1FqC~~~~~~~~"
private def z3 : List Nat := eval% b90List "`Exl#/|K[|]|%>sd%Qp~>s<eKp,JoIL41dl'jFC~%]iS36k`E|X5)yt&;pp~;ljy[g#a<bG/*VKFyw~&`4MOV7oP>WO<;@(SX~Nk9hWN3_%sy3Sf{Wc~'#<zfU&hg+O2jtBAL~;(VnSBn6b+L|oV^*~|hQW87Byc7k>`vj~%6(d.l;I6c#q,<{~%+P'O{p#]g<19l~1R1iE_E?tXWh~h'5>7<T8PP~%n*:<@;`.~*eCpkj}~2XpT(~5%.~/"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List ".u1|c,AQLxSf#?rb9Grb[qf>}~$U.[nqzUWo;wAq@F`VV`BCg^O~'RL6u+=nk=SQPj{b[s%daI>>~&1(C_=,rCNw1r8Yx.nf,KY{~$,Ciw8Xy:(jfQgI,s{|q@e~9[iSr]1wL(V7O2=#cq?R~&=hjNVAz$$:?N8)?QzV~DSh:.Cp^8Gm#S9/tu~%eJNKJ4pmouI3L=H~2G%kW$R<?hBo+F~~~~~~~~"
private def l3 : List Nat := eval% b90List "4U3HqwpCcM>kjT~441^Y}9{P&MBO7~3ek;6uOQ:g_0Oq~4Ia5*l@WX<P4Ac~+XRu5CEWLsvP%y~,TxTN*u5{EoHw/~'`Sw9BF)X(rLov~%xgq.8v9`%0b)s~$1ow`zG@KULZ%[~vm#p>2t3d+ff~~~~~~~~"
private def z4 : List Nat := eval% b90List "CDmio:&At*E6yX=6%X~+Z5RK[EtWqMm=QLVvs~SY/z)6|Ybv:wJ8V8c~%fQ`Ki*9&}LEb_U`<~DLnY3i*MAKAK[s)_~'7UFilkhpV{`1V+Z~G1t5vO<up7LV7cF~%?0FO@@pN^e2CL+~,k|a7qlYyxo8XN~84M@3piZ*,r22~6DL1P#PdXl6G~$A`L;4#B{y^~)[NZ}MUlE~<oyJ|T`~i,{n5~$Ku=~$d~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "$&>cvvv2)8DQ;24XkCA<p>y@~0|bwPUk)*4UIEA0enB=Sh[F~IFxHvEq'ZRxBhaM/D)e7=(~<gX_vu|Uty'0J]m?65`_o~+7A87>v%J8F0>7HuP,1<~$ca#w`Ic?vJ9{>ei2]`~9fBwm[+'mN7AQ`qqA~%<Ccm0t$f]>fB)]f~2kVgx,_^OTZ_w'~~~~~~~~~"
private def l4 : List Nat := eval% b90List "5su2+JMosTyQMX~6lTeznv]yQZ0cP~6phQSg1R&rf(+}~.iz*930Ef<MT]I~/;5^OUFWqAY.Dd~(JoRyLugecLNzC~&Up*'r9.4G3|OX~$:/VF{:Jov{C6+~$OGDoZx<b.&.n~*[x|dW8II_F~~~~~~~~"
private def z5 : List Nat := eval% b90List "+9nZzHZ;M*ZV$?Mv@~$rI&jT$}WNZL*obsD~+NXJu>QOFtK}Z<oq~?jn[MF*D{?7VZ2j~&0b2pR}JT&(Pp[.~KpNbTx8I9swu&d~)j0T/i**v$T6JD~$L`D=Soan`A@IM~%<y^nLx#<()I{~$q$o@FqX`*OJ~$b*[)6L)efG~.r`5wY.mH~Yt)]Hx]~%;_z.^~)5_n~/e~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end WarmCore.Intake.Light.Stream.Stream16Q17
