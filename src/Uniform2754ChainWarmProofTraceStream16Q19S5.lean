import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
section
section
section
def s : Setup := ⟨16,19,1,15069632479549591020380023,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~H3rx=6.g>)i3+~$>F@|EImQ(5tj~%z]K/}1x/0Jj+~c(%S)c2oJGjo<~(N`7'*l@odc$~BC@a'8f2+y~$4fCJS_X%~$z>{;W/"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "G|gXEil?*(J_oaC]VpuGXWvq4wagR~5`P?$Rueg<gYL10ut]9&'vymvqz=U~$2^M'hA),y&tZB>d'aCt[hoxcf&l2~&;z@P,0Q>]`*,PKEx_9Nk;GRPIMX~([ZvJ7r6)gp.g7D.N7*1]Et,dD#~)fzk&&|Q?[>4|4pct`v=OQ4%:e~)%=m6qrYF*fY+7^]0$YCMLk+3~'3va6>rD?4)Je>8:&gKED?|2~%>ug$6;we<J4p},^zt#*yUn~$$zC>CQ@<XA%213Xy4P_Gs~DiuxXIiP_V,Hd@1lWMJ=~,Yy'&ZCiEyK8<42Q?)O~%==mjd#s^sc4TheqdV~Jv1_/*4sMH,UrTZh~(v3mAyz|S$jftfG~~~~~"
private def l0 : List Nat := eval% b90List "~~~~~~y>1qw/L51CldR~$&=)[rCiWC3he1~[@,Va=hMIbgD}~+4[8`We9q,;5I~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "%[_m{{xv$?y}Ob?vGALN0~&wtjzfVNlSLzTqN}|AaQ.~%[|KEc=3;KwoWjDnmyra0~$&)ZP:,q=8Yvl^`DG#Or&~;ZD|ROmrt|kqxe(M#cLN~'.U.[WJg)c<3^@OIAf?v~Ox(mO8G9;Mf{tW/%mcp~&U<%3QCR{T/(c03oq=I~4CB0/TT;jI_4oJ(Kk6~NVmAga}a|eZC0NwhQ~R+me<tZX3(78i|(o~&)`]dueMv/Eb^dc~2Yk]MvRvd}?cN~[5&H9hjdtTm~$o{;5<)f|5~'7%_&|Bq~*2tchM~+TTh~)G~%"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
end

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "2YF2;l>;z5@iS)VGP$kX2?y/R0IQ~%a[Q^U9=2(#^qMz=<wSiF$(ZxezC~*;ySqEsG@tV2N8;bLM<@KQ+wh|#~'V;XSQ1kJh/:4bhfX|%.9Vxqu]~$KgK=tKhkH^,xi,x^N/f&_y8]~=fL5Ppmmh)]Z6Xnf9J0ou,}~&YN(W.4HHQV2AUS3QnncNd~E;MbRQy9JjvPXyQXZ>/I~%^hsSY}90Q}6T1qM_;n~1{)Y[Q/j`U`&@Qkv$~~~~~~~~~~"
private def l1 : List Nat := eval% b90List "3T^'=O9P_kr/p7~7+q73yD8yB|Hce~7mYy_n&KWjKN4?~8XC*k)i[k.c%cZ~?&G?kD>[|BibQ$~:[:fH:fa3xdAuu~5dd;p2TX+ga)4e~0+cyOntuOuY3G&~+J(??ncWcP/_uy~&:gYcoH=#^yht,~~~~~~~~~~"
private def z2 : List Nat := eval% b90List "rqdfY:pZ^;|k+@N<sa7v~nJJV|q%2:g>QFb^8;e}9~Di80Qv^POfJ%dMTX=7[$~,bYZ[:>DDsmZE,h4BX%>~$vBY2'Xv_f|g5>)}Hu,N~;&Pfe#;)tTFuw}qP&]{~%2o|P.<b<L:d^lhPm5?~0RC^;5ixl>n'$V=|nY~SnS]BsP>kA^t{=P/&~$6Aa,6YK`cuml@=FV~$2c)0(8K?kCXIyE'~,OX#1oT|e*oN^i~b`2i//G4?=q,~&Vt7];<U`Se~2J=J(I29{~PfD3/j4~$1j3f?~$pw6~$s~%"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
end

def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "$m9z[yo|EUs`Vsvu,f{WxJFk?f8~:xQJ_:a4>'bK.S;El#E'Mh6?PO~hlQA8?t?n}1npT6&KB;u@Ckg[~Vn^6{'%k.woic'lnH&'.tqYT~7X8bd?_)m%,d/yfdFG=<RSL~'kX[BM1mbs,/zN|Zebygxc~n7]rT:b[)|ef^,1Gu;iG~,@OTsO{1jQlyY>%qz&;~up#tnIFiG>2>8*4]M~(lpE5{/t&T<Fqg_1~~~~~~~~~~"
private def l2 : List Nat := eval% b90List "dW:>c&>AJH_PVI~h8'>H#CW}%Xpwj~^1XReq;<k5>h'u~Owe{s/0am'r?t]~R#`UfX|+7FrB;^~CCtY>N<e1}s{?%~<C1$hZF(zhVN1j~3|aP</}x9D8,K%~+.6JLo+=)vwE`G~%Na5Yrnj8#e3QP~~~~~~~~~~"
private def z3 : List Nat := eval% b90List "&?IC{{'`mi8mDS&F+%9{~$Q2Jj+u6,3a#O,$<{ln:~1M?2TP7&Bg}<Eutj,A/~$Ft8[oEL?U1EN%uvmJf~7*qD+n0cKuZWK*{,@=~%PlMT=J$z450x#l;mu~8q(0bNf:}t+9<JpJf~$C9_5*&@8G|=g?}_'~(1;{}pc<%60,vVc|~/Tq9SzJhV=t5QP=~/.07vu0|,4L{E6~$%817/PGiKB_/~)dH9nm#585R~FrYa3(H=G~$X{c&:Gk~'|S*gI~/Sre~6a~%~%"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
end

def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "3sptJ2|*`j`wNPHjswDD}_gX2~%DXBr2Djk:GTcU&):YspN]0=F~*0]U)WAnnXkfz'kdr.Z%t1Ou~(Q6WV)p^tlGHHm65dt)e5Y&~%43IAd`.EPv;T:C4b}QAL(~Tk$6^e&R2vKgoXbq`sDb~+XMGt1?:7Yh>L%r@;2K~$.fFsqn@Xf*pUWb8NU~,yn}m`yH`KlP&mAy~cO10#R3E;2086Z~~~~~~~~~~"
private def l3 : List Nat := eval% b90List "kUD=gGo`[40cV}~l3)[?:j0z+x|p(~XcVMp+bZGY5G71~TS(R%m}Sha21VF~Pcf%0smOj;DXFQ~Fpm)4MOJu1d.cC~5.lGdXN|mKMI#Y~2BdzsS#W1/<_T?~'J|#7_W;ICO1(+~'AxMMNEN&c.__~~~~~~~~~~"
private def z4 : List Nat := eval% b90List "$oNeTnewmT'XmXO,2>6~R%Mk5#5ftT'd@*n<XW~%y(|r_4jr[c_a&>%if~3I4/t(wtjBSv.PDW}~%&VUOk<T@?'RDsd{o~;V6NA(Qd8X/LDc3f~%6@v_'x(]3[yq^be~0r'uu^XvJ#@:?SX~Xp%FP{$51>u<x,~$;^Uh)sx_9jc,X~$3Oaby:XFzt'n~,^yZ[dNp@X@~d>'r1o[Vr~&c<{p.[g~3*N`u*~S4fB~$8I~&~%~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "$[Ju?*x2)+.1P46[SYJx@BMT~98Bcdcs?fV:?$^',#DHWYai~d9Syp?]Vg=6(d{(M&]j6;`~RIIcr3@7#*mhU(]]D.&Uh~5G+`N9mg`+di9<t$a969~'/)y0^x[Hnr^1h[iVGF~avO(;TUON$naPy/*:~*O$%'Bx3B)6kVb;e~_2yCv4bqIX;(Gd~~~~~~~~~~~"
private def l4 : List Nat := eval% b90List "c*<DzJA)v}GI.q~ePFAm1jkJ9;,]{~`nL@dsUA`D<lD4~Xm{K2Y#BY3t^8B~ELL:(<`(f)aG$M~9nQb}e?B?9<sXJ~2V1CZ%A`Z{zOVC~'6^RcaK7i/60kU~):ZDACXVIsYE2~JT02]zIAO6;~~~~~~~~~~"
private def z5 : List Nat := eval% b90List "R(CzLi[artp>2VqLs~.mvcKDI<mf=qetRHM~Vecep@{mL|=1&j0R~$vc<To.r:ri'nf;K~6RVQ{Yyl+(Gz04>~%U{jVsxg1Zs|_$+~EoZ9Ts}u<wlMo*~(Llq#54>X=+}tl~/$CW@y@.]pBol~/+<H_Zx6R9xo~.=SGS8XN^U'~yElG,0b=*~)63&qNOz~D6F}#D~$N$^w~'X|~0~%~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "2Sd;QX}fS(V$l}Tf/N(7pv~%/Lw`fG5J0SB3F?VT<+&_i~)AL]Fa+9=IBCb`2u@Ox]C~'^B=rnAitigLc{{6eL_t~$fo<A}aU/r0/;3dLI@S~Hcd1x%4a{>om|t8jj~)*kyM0Vgm8AwVACN~cDDbZ#:#<jr|Zb~~~~~~~~~~~~"
private def l5 : List Nat := eval% b90List "fFuMSxiW>m?b3B~jawF6u$Nk5I_{n~R}O*/XITaGiJl$~Ih|v:dpYHI[)9L~<H&iggeBLz0l1V~3Y7?@wPU/CmN$j~'X[WXZgQh?p+D|~)_Pct=idgEqu`~[^>'o9&tsmw~&plX<slljk~~~~~~~~~~"
def wild6 : List Nat := eval% b90List ".0ba.3T6V}Td*yyG~%7&+'DloK{?;l&,2~,yS^?|JOF7DN3LN~ag4X+x$VmWD}jI~><V}qra,^5oS#<~3nu,/P3DuRKvh?~'ZUGY'^ng1G_KA~)j]J%K0Zzv=zQ~$,)g`g9?3W,z~$,ptvxkEyYi~$%a%X`D6yi~+Kx<#p{l~[=@=Ar~&7{yo~1.G~N~%~%~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream16Q19
