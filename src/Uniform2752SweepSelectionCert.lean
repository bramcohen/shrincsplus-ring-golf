import Mathlib.Tactic.Eval
import Uniform2752SweepSelection
import Uniform2752SweepWaveBooks

/-!
# Certified ratio tables (166 `(r, d)` pairs) and selection/late-forest checks (624 triples)

Regenerate with `python3 -IB generators/sweep_selection_cert_2752.py`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelectionCert
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelection
open Short2755.Primary.RootGame.Alias29.Contacts.SweepWaveBooks
open Short2755.Primary.RootGame.Alias29.Contacts.Wave
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

structure RatioData where
  r : ℕ
  d : ℕ
  M : ℕ
  one : List ℕ
  rNum : List ℕ
  rDen : List ℕ

private def b89 (s : String) : ℕ :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 92 then v - 37 else if v < 124 then v - 38 else v - 39
    acc * 88 + d) 0

private def decTz (s : String) : ℕ :=
  if s == "" then 0
  else match s.splitOn " " with
    | [b, t] => b89 b <<< t.toNat!
    | _ => b89 s

private def decList (s : String) : List ℕ :=
  if s == "" then [] else (s.splitOn ",").map decTz

private def decRatioRow (s : String) : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ :=
  match s.splitOn "|" with
  | [r, d, m, o, rn, rd] => (r.toNat!, d.toNat!, decTz m, decList o, decList rn, decList rd)
  | _ => (0, 0, 0, [], [], [])

private def ratioRaw : List (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) := eval% ([
  "47|4|5UGe)naEdg 6|$Cb.==#oV 6,%gVKe'Z92 6,(bIOfI?/~ 6,).+n)b(bo 7,*&Mu;)wY2 8,.El0W6X4s 9,5?v1;~X5( 10|$,D53b$,>w,$|$,)F0Qt$dnM}rKqQw 6,$7mbUf*HTE:GrmPCS(.B[_ 12,^1rpD^`#zE]H6Dby?vLTD&PFiRx[i 19",
  "48|4|%(=b6jFo 22|3zZ$a6 22,CL:fOs 22,e'1v6D 22,i[2Oho 23,sq(QAB 24,$4>7+{2 25,%%Id;P2 26|$,%81{,X,&|$,'{fxD9Gj}Kk 22,&=NLw4t{%41r?oG& 44,B.^qH1:z@]{a$JX)2r@GiF 67",
  "49|4|7CjpbIign6 6|$SwNbYRd_ 6,&/RdjBYD( 6,)M;`<Bw$T 6,)vzC)D%.6 7,*z#dZIdlB 8,/RKtOBDY: 9,7&Y7ICFFR 10|$,FCCKw,^$,&|$,*X9xwBk`)Oora5V 6,&<UMs3I`*Zck^U;=$ASKJN 12,%c}m)6fQ;v>C%d9:=]HhcgmZ3*bW0V 19",
  "50|4|$72+VwjOvV 10|+{xn#P<g 10,7;vz4$`B 10,Jk.wvhl< 10,MMV6Y5;_ 11,SKCw5>~J 12,c4w/U3q2 13,$5;+]aL'k 14|$,+Zw'w,N:,$|$,0CI4whp89f2UpV 10,w%Rb(>YsVJiQrG?AYD7B 20,%$Ujn1ZJMk$Iay%DIRj;F9Nps3F@ 31",
  "51|4|9>#[UY`6RN 6|$fewBeU]V 6,&S]$OBe{k 6,*?SMy4x%m 6,*mR%pIg_F 7,+ylBRjxsk 8,0hQLM#d`{ 9,8u:CFl[E{ 10|$,HWRx_,+YL,&|$,+{3{8oU3NV>99wV 6,[[Xz@Y*8n=X%:K^7'{T_G~ 12,&jaLmI8=3v'ENk0?=@l>><U@f;q+j. 19",
  "52|4|*AKRm/uK6 14|]ihD+9_ 14,$>H}Jd}R 14,%`Q=pqmu 14,%pfw0{8V 15,&;rgu&$J 16,'<Or4PtZ 17,*4X0_2^{ 18|$,%>weg,%5_,&|$,7HV#:cQ=;?$a$ 14,$nU].iQ^:pHZ@IHo)A]6 28,4v[h>aMQ*$grKHXtNPbzozr/S> 43",
  "53|3|X0YVzS%z|'*bnN%j,+>vdOpr,6)o4uQ^,%<%p)e0 4,%T.:aXP 5,&3//WV@ 6,'eY02N@ 7|$,6MF,&|$,0R=q)}y[@YI,.v57bHK%w(1e~p78 4",
  "53|4|;DZ{(8fLRo 6|$z4^$_~Go 6,&}(kiq>)2 6,+8Z.l^Coe 6,+k1hfCbFg 7,/&9u$$tV( 8,2+I<[:y.2 9,:tB&m+Xx( 10|$,$R@*_,~6,$|$,J2+9(24>EKAWhV 6,*gWwUblWs;C{fasdK3q9M_ 12,$gNR:O(DX^3sTG0$^l=;N>xWg=0NL@ 19",
  "54|3|$`C_8f`D 5|0m<)>0 5,<zUodV 5,=_m`HJ 6,?.0(K2 7,B7vp*Z 8,I@5BhR 9,Z}L)UB 10|$,+tD,&|$,5oWA?gnxtF 5,3xllZ]n{rxtHyw0 10",
  "54|4|$M}SeA3FtV 10|0I&7n646 10,<6%f#pOR 10,TwNzA>hL 10,X4(~>[b_ 11,`Ef]2$8{ 12,qwPp5Ows 13,$K1eOn5Ls 14|$,.i#a6,'TL,&|$,4dol*7*:~MBjo$ 10,2Psxt(O84Cmov31LWCspD 20,0YIeaJQ:&<SRx[[/rn<HqKg:3W(w 31",
  "55|3|]DGho`YQ|'Qf9~%Q,.1iy7&Q,7maZay#,%Ox?dJF 4,%j_cK2F 5,&L4:k(F 6,(+RG+cF 7|$,7.&,&|$,2#bYC[MJtE',0toC<xmsrB(J*+@8 4",
  "55|4|=X2qt?(xCF 6|%6F$Z(BaF 6,'N%x`KiEs 6,.8rees}7] 6,.p;>BF=*F 7,07fI7oyEs 8,3TYaz*[@s 9,=$BZy1*.s 10|$,M9r1V,$A2,&|$,1DnVduAL6@]E{CV 6,1[S&+:e]mE]hioWD^NX&ak 12,*4<)&g`<=YY4#$5Z^HAhQBQ?3&[cS. 19",
  "56|3|%NZj&@q 11|6sVr] 11,I<IJ( 11,J>a1> 12,LI}$6 13,P}gQo 14,[CuPF 15,v$eJV 16|$,MT,&|$,$?pX)b.As 11,Fm'9.k};*6<?0 22",
  "56|4|Ub)qJ6j6 18|'Gx6s2V 18,+x@V_3c 18,7LeGu_u 18,8a@dnJ6 19,;FBCKvs 20,Ax@YPjZ 21,TR'$A{R 22|$,^}u.,&o,$|$,GeNBp#]1x&?V 18,$^LxUNygXfpz%n[srw 36,7qT+nDniTzC`q2jPcr^nZ@/i 55",
  "57|3|al8uI='z|'z5(;K9,/'O<{Ur,9`B?[yU,%f*wIE~ 4,&&Qg:WL 5,&g]TUdm 6,(P$lg{D 7|$,7gc,&|$,3^=JAYTmabI,36HSMuv)K+x=~CJ& 4",
  "57|4|?z7A$zLm?$ 6|%MId&8c#N 6,'~em;GsFZ 6,/@fBMUI&D 6,/~:>SPv=. 7,1OcjEmXf2 8,5+QsAUUM: 9,?=h4b#E;{ 10|$,Oa%pg,.VB,&|$,3IWY%u1w+9%ueOV 6,$<7GB>?jg)/3TzV>bDnFyNc 12,.gvrH9z^Ww7HhCC^Va$8L'/`Tdrs]V 19",
  "58|3|$xjT3T0V 5|3=?Y%{ 5,Ay']T4 5,Bg8>aH 6,DG]`hq 7,Gwj^2i 8,OwDLqX 9,dZ^Wu8 10|$,.T$,&|$,:AbYsHj+#w 5,:>'KaTJ/30eLsAX 10",
  "58|4|$i/sw_q`L_ 10|3>]z/_o$ 10,B%vkE(QB 10,avP*}Y~u 10,elR?FO}N 11,nE~Z;yAB 12,$('2*f=Js 13,$e)}/FyuR 14|$,%687(,'qg,&|$,'=0s{KKen()Z%J 10,:Gn`l#p3KOs^M.h>JYn^. 20,:I}/jPGUjt]JtTp;'wv^uIZv)^1. 31",
  "59|3|fMU8R}`r|(K/oaij,0$5j7tY,;]+D}9+,%}SyyHZ 4,&@cY+e: 5,'(S2HYB 6,(u1I%Bk 7|$,8GD,&|$,5IiZbN+XT`9,5qAAx@cV>bMMxIC8 4",
  "59|4|BPCFfQExNN 6|%gHVC*jkg 6,(WC7djUCs 6,0PXsZf$@4 6,19SBMM}7N 7,2qWjpFGq{ 8,6iYvKanHB 9,Ac)aSz8$B 10|$,R46>g,+k,$|$,5g8M2Uun`WJ&St. 6,$HaF2JNsB7KIJwIvr3y&AJ 12,'FL$#}~WExa?dZ0KQhG42mA}(3.6J0 19",
  "60|3|;~%.o8i 8|$ytQTm 8,&zFHfk 8,'(fUIg 9,'>+<@. 10,'hJH6_ 11,(mSPK$ 12,+HP{ao 13|$,'wa,&|$,$PA/[EUO[V 8,G_xM;XD?[`NWDi 16",
  "60|4|/YFRTT*N_ 14|~TKjfbN 14,%$j}SN:Z 14,'3`0Y_O< 14,'Jy{~eG_ 15,($6YpG?c 16,)I0V.m6B 17,/?73nP9J 18|$,%uNH>,%Qy,&|$,G(/`*}aw3]Lzw 14,'X``#H:2xx;+'~4gkNPq 28,[EDkrvYCHL'voaN()D@W#@tPJ$ 43",
  "61|3|kCmy#Kbj|(x]/aUz,1&'TDUA,=d;t~OM,&;?^)Cq 4,&Z<M}M@ 5,'Gt9qja 6,)Av9pq8 7|$,'#Z,&|$,&`}:>1AsV41,8v@~XvYy_@+^$+li 4",
  "61|4|E631YE$ti> 6|&'Ka[9x@6 6,)6+I>Gv?2 6,1ir7]{z/m 6,2WStTknsg 7,4Bl.+p'qZ 8,8VBcsQih: 9,D;mq^Jt?J 10|$,TgDNV,/6w,&|$,8E4~.U;`7'8G~*$ 6,${'Uz`@KB^p8oa[Lu#?Ok$w 12,6WG=T$4&Ar:;gp54H~T.4n*23Y$*kV 19",
  "62|2|%twbFv|7yE^,$64< 5,ZUD 7,@fu 9,3o4 11,+F@ 13,(2F 15|$,$|$,'.[M<E",
  "62|3|%:aB>Ahq 5|6(/_lu 5,GVGAK( 5,HN%9^V 6,JB_]BN 7,NACclw 8,W<N~+F 9,n'c0(N 10|$,ju,&|$,%'EWZu@g@c 5,Bd5$[nT<mfO{G0& 10",
  "62|4|%+qbB*Zh^6 10|6a4's9y$ 10,HsOei0D( 10,oz/]Ls%< 10,tV569{iF 11,$#`%T:Fu( 12,$=iu7c)kc 13,%&?ok#08c 14|$,1<4/6,*,$|$,AYdEQCoavn5cZ> 10,Qdd}R63(77H47};`st~ 20,1ip6CdbbX}k0@_`&SSDsWQ]OS>&q 31",
  "63|2|%{v#jp|8VAC,LNv^,%R%T 5,$?J< 7,c/] 9,GN@ 11,:1_ 13|$,$|$,':<#tW",
  "63|3|pNP>c=F9|)NiM`@Y,2/7^o$b,?v0#vIM,&TK8U'F 4,&v:Ws`6 5,'ghyLCV 6,)jEA1W6 7|$,9aa,&|$,9LK(qc@k6AI,<IK{zzS^VnXtsQzP 4",
  "63|4|H);eO/={qo 6|&F]F%u+c6 6,)r60?m@~k 6,31~)qA4bL 6,4$cBMhk$w 7,5wm?eEC^R 8,:O6%+)}p( 9,F}P>j&1B2 10|$,/)cs:,/S8,&|$,'Mm?f`8x5r`;W>k 6,%K'$n40n?{M96&BYvK(b);X 12,<Ajlv81S.<4m~N@r?.6^EpK#Z(_j<w 19",
  "64|2|%t<s 13|8* 13,.] 15,'u 17,%T 19,$D 21,i 23,N 25|$,$|$,'1%V 13",
  "64|3|W/^VB 20|'G<_ 20,+tEP 20,./DL 21,.X]] 22,/XF* 23,1m^D 24,78=D 25|$,As,&|$,8<PSH7w 20,$y>th^)ZscX 40",
  "64|4|$Og95PN 30|1e&dN 30,>mE'B 30,Z3~CL 30,^IH=_ 31,eR2)R 32,vF_eB 33,$KV%*R 34|$,$.ko,3c,&|$,$od4CjN0~. 30,TJlIb}?y]]&5.{ 60,2v6j@seBh+Y8:nA}a2$ 91",
  "65|3|uo%PK0}j|*&[I'VQ,3;n5'lA,B9}l}ev,&ozz0Bm 4,'9a1k6L 5,(/4KbEe 6,*:TbnT< 7|$,:AB,&|$,;e1mZjt)zVQ,@I*O=V}Q;}I_mGU0 4",
  "65|4|K0;=UOh5:> 6|&g*6oxnzN 6,*XqT3BA~( 6,4]H1L:I@e 6,5WMx4H2*g 7,7^)oG~2}B 8,<S_RFKAes 9,Ir]DAV7Zs 10|$,Z*a&_,6,$|$,>]ZY%1<VX8HY>X. 6,'bi?V=vcCTgR1I{~RAv5V 12,/:~2^+li`YBv2A6V89[K~+;[AawkXq 19",
  "66|2|&8H)4#|:MB#,$D&] 5,bT] 7,D>] 9,5`] 11,.D0 13,(cF 15|$,$|$,'_?(h=",
  "66|3|%X2+URZs 5|94DEfF 5,Mpoij0 5,NrP_$] 6,P{Kc~] 7,UJp$u] 8,`EcNT] 9,xC]^*] 10|$,%3N,&|$,)Wq^~[)KuJ 5,Mdnub=dO1drccFX 10",
  "66|4|%OPPDtqm?F 10|:Z?Ycv*F 10,Pp+6OeIs 10,$%<:fg*K] 10,$*`<%#:HF 11,$8L[7aeIs 12,$TB^KYb4s 13,%H**ENXRs 14|$,2[:xw,(QB,&|$,JeR61(`e'q3)R> 10,W//bG_rVOLIW/:`srC7~Z 20,hX&f~xM]y~>0r[%R$KvtMzImP;HV 31",
  "67|2|&?gM%p|;.e),QYU^,%oJD 5,$Mp~ 7,jVm 9,KJ8 11,<Cw 13|$,$|$,'kaUE7",
  "67|3|{Jsj'_iz|*^;R;nQ,4N%9MFr,Dc1GM/^,'2x*X'k 4,'WXFaxZ 5,(Q3r+ws 6,*fNFml{ 7|$,:z~,&|$,>3or]7gOgVQ,Dy~)0f2(M38R/Qa0 4",
  "67|4|NEj$=Be:4_ 6|'/uxDs>}. 6,+E@<C%eW2 6,68T{Kc4Je 6,7:>quR6=_ 7,9N)%xZNOs 8,>e7av[u5k 9,Lwi:@zoxJ 10|$,]qnJw,03m,&|$,BBndm=vc[PO;k_w 6,&`JPL}*$k80p5=+#N(X7e>e 12,M<E2g'Df*C080sJE0eCyP%GRv.yPJV 19",
  "68|2|.@~Y{ 5|d[u 5,DWT 7,5'D 9,+>< 11,'He 13,%My 15,$PV 17|$,$|$,2W3OV 5",
  "68|3|CDjX<Vc 8|%fQ5V> 8,(Sp<4X 8,(`cs5e 9,(y1MmL 10,)Su)Ke 11,*ox&9T 12,/})x{< 13|$,(WB,&|$,%=1W+Cb(*> 8,g0`XN2{D@<QR1q 16",
  "68|4|3lkCH&>fw 14|$OsZ9J0g 14,&$R3Foek 14,)7De_o6T 14,)WHLV:3> 15,*E8O<J>{ 16,.9b[N.6B 17,3=.@MS%: 18|$,e#3B,@c,$|$,0q7w4$pOVj'Rk 14,$3qs$neydp6rKI9OazK: 28,[i^+VA@WN.(WmzqgV+WVV@_nNa 43",
  "69|2|&Nd<q7|<L(},T=45,&#<D 5,$UG* 7,nLL 9,MO0 11,=PN 13|$,$|$,()~8*/",
  "69|3|$&=RDGN~A|+<hAc[I,5f{sN<z,G=srW?M,'PEq`%y 4,'x$QUh8 5,(ujF8+i 6,+:5K&Jq 7|$,;Z_,&|$,@mBL43u'_jI,J.=?rx%9c_5*~&;8 4",
  "69|4|QmM3Ib4Wfg 6|'T8W~r=PV 6,.6jHGeOl2 6,7wt&f*iU~ 6,9%_61`4So 7,;J<0;}E[2 8,A'Esfc)gs 9,P3KzHG;G( 10|$,`c{V$,$^L,&|$,FNs.`wid#D:4wPw 6,^/wx9L6ZaH4)sy>*=d%7RT 12,YGad;>%%IFwf$sh:1lK21H{g^:5_%> 19",
  "70|2|&VAcmf|=0%n,$RiT 5,iz] 7,H(4 9,7ZL 11,/FX 13,)<_ 15|$,$|$,(8wH5+",
  "70|3|%y@svRh< 5|<^^oxq 5,Tp`nx> 5,U}tbRB 6,XB9_W{ 7,^>NXAJ 8,i=4J=( 9,$(SP&%: 10|$,0M~,&|$,M2yQB<p}S$ 5,[u<({<FlA#Dbw1X 10",
  "70|4|%vBuhRhb)6 10|?1vgq;b_ 10,Z%UyVeps 10,$:(_J@}yT 10,$@BoGWJ~6 11,$M}JT$L5c 12,$n~/p{2O{ 13,%la@Fjc5{ 14|$,4&AQN,SZ,&|$,V.mZ<_<9@*):e$ 10,)i=FSgi8}}_tPF;[Kqgh{ 20,$=g'DXB.30%ZTk$;2Wo~KtuISjfiF 31",
  "71|2|&_&21O|=mq;,W%`+,&4T* 5,$^0~ 7,rKL 9,OXa 11,>`> 13|$,$|$,(F&mjh",
  "71|3|$.FFN>9uI|+x5GkN',7)n7Qz9,J#RCW{5,'pAS0.w 4,(@#fGQo 5,)B&0Uz. 6,+ierIMN 7|$,wq,&|$,$8u+vCor>S9,OwMJZIVVdIBsb$+a 4",
  "71|4|ULz#%anBj6 6|'}1E8d4/_ 6,/+POy{nP( 6,9htg(?=BT 6,:y#u`3@R6 7,=R29Gg&`B 8,CS_CfcO^: 9,SX8Aq24BR 10|$,c[/Iw,$@P,$|$,K*1P44(SXY[dk`V 6,YyWoBB[Co+ADRpf){x>rS& 12,;Xou8U)kx*t.#r=TH=yqv}+6?/fk<q 19",
  "72|2|%W)ZR 7|6Tm 7,+o~ 9,'P* 11,%@] 13,$8u 15,b& 17,I. 19|$,$|$,&lDy. 7",
  "72|3|'A/'&%R 11|H*P3. 11,l}[t& 11,n]}#~ 12,r%z9* 13,y7#S~ 14,$0'M]e 15,$Uhljm 16|$,%yB,&|$,46CG%kkY$ 11,$DqpA8g'_1ULza 22",
  "72|4|$*6Se2yu. 18|.q(g^9o 18,8}*E=dc 18,N)$q(o4 18,PG(1W'N 19,UIjRby( 20,b4H6X5{ 21,$&K36;cR 22|$,}hZ>,$Pc,&|$,$6NQk='/*ZaWw 18,%`0/ICzT^^)[QJmGNd: 36,(udqJ+.y^%W1n=w*X1aons3U> 55",
  "73|2|&nf*t`|?9)t,Yr$E,&D9T 5,$f+e 7,vSm 9,Qgq 11,?qF 13|$,$|$,(aoCN/",
  "73|3|$4fxBWWhj|.]]<xt9,8Od@#xA,LrAwen^,(7nAg0D 4,(cY=5)~ 5,)i}=^W] 6,.A/eqyD 7|$,<t{,&|$,Fd.vP%<*T%9,VON)r&m}dFs(0j^@ 4",
  "73|4|Y?woN]'FyN 6|(LjhXo}BV 6,0'cRf/28k 6,;e'D&`WQm 6,<}qrP+l]F 7,?g9COEiik 8,F3W3ac#n{ 9,W5_}WfmK{ 10|$,1vq#B,10c,&|$,+^:W&FW~BZ(wpYR 6,)TV}<SnFDWB9qo(Z_S3a~;: 12,~2:#eK}]k8Ltsc?rDINv(=Cq=4qHC. 19",
  "74|2|&vdXA+|?yO+,$cC~ 5,qmD 7,L&T 9,9_] 11,0Ma 13,)r6 15|$,$|$,(oQMUn",
  "74|3|&C>hBg:_ 5|@O]3Vk 5,]Y2D>L 5,^qOQpH 6,aM>9w0 7,fxMEwq 8,s$(EEH 9,$6]?9wq 10|$,1._,&|$,UV$8IRTk9w 5,nz8;<<<}#3ad=3y 10",
  "74|4|&GeVTT1yFN 10|DD0g9O(g 10,eV1kk:V( 10,$OY%W00E~ 10,$Vnt5Z_E> 11,$gQ$RW2DZ 12,%2}zHAlBR 13,&;Dw{*@wB 14|$,5SGlo,9&,$|$,e5qaAqI3kmY)). 10,'$ko6s<b[e(/$FS4b$`0@ 20,d2d=~bty%;.^HLj.QJw*nMx%m=aa 31",
  "75|2|'#k+.h|@aft,]j:#,&TDe 5,$n=< 7,zfT 9,Sza 11,A)g 13|$,$|$,(~Dm17",
  "75|3|$;D^5+0mz|/E2QWHj,9zk;Gcr,Or[e;W^,(YuR;vs 4,).mCvB: 5,*9^}#&( 6,.tI&?y( 7|$,$t0,&|$,%pA$.?XST+z,^p`(wm0.k<D;xP?8 4",
  "75|4|^F($Gzz>co 6|(z<KeDAOo 6,1)]yQ8+C2 6,=lp*0~@we 6,?3cqx@n$g 7,B/$Dj9xw( 8,Hz`>5fl$2 9,Z~BF+mr`( 10|$,i^HD6,z@,&|$,Uqz9dbgW^rMfpDw 6,Z;LW)U+~Us5FK;5hSCKopq 12,$<N).YCkwYSF2[sqMC`]@Hq.7#>5;Rw 19",
  "76|2|0=Zy: 5|t2D 5,LE< 7,8{e 9,/=L 11,(Jm 13,&#P 15,$ko 17|$,$|$,5vqA. 5",
  "76|3|L.VC7Ve 8|&c'=#0 8,*N@tE_ 8,*]ylyc 9,*}#TOk 10,+c:['{ 11,/=;66B 12,3#F*O( 13|$,$:H,&|$,`T/pU^u)s 8,$@(Df7whUb=wf40 16",
  "76|4|9.MEYcz'$ 14|%1:AoL>g 14,'BQGR<PZ 14,+uPVi=A~ 14,.G01j+Wo 15,/K<oss^c 16,1r&+#IBs 17,8:)n'K8s 18|$,'ATzo,L_,&|$,$/2xf&$g_9]%NV 14,&6VTHG#;s$Ev:rcER3z$ 28,(.dryJuByP._MWOhS`$jc;BN(e$ 43",
  "77|2|'672kh|B3o;,`iB#,&ev] 5,$v`] 7,$$&] 9,V90 11,BAF 13|$,$|$,)@]6l%",
  "77|3|$B:y9aUBQ|00o_+TQ,;R71*hQ,S$bnIw#,)#ZBLA0 4,)Tc4W10 5,*e)F2I0 6,/O[o`Q0 7|$,>5>,&|$,MOL^$DTNJE',g+q4mz?':nvFd]Q8 4",
  "77|4|ba$wh>CC=F 6|)PeB@}JkF 6,23Ub1.Pxs 6,@%j%`TyU] 6,AP&VWIQVF 7,D^%'^V&xs 8,KwNRht:Zs 9,_~niX9U8s 10|$,lhTJV,$Iw,$|$,]0H^(R3/NM(c^wV 6,$'3UDmZeOwTn`mhqr>]SB'6 12,T=6SkUrztm)FNUsUD<$)X~nJP8T(Y& 19",
  "78|2|'>Udb+|Bw`n,$sk~ 5,z*m 7,P9e 9,;m4 11,1YH 13,*P$ 15|$,$|$,)O&:rM",
  "78|3|&j5hjY2a 5|DdxLf] 5,f/V77R 5,gRS<eV 6,jFp7qg 7,pI$FYN 8,~[QnuF 9,$Cb+3q$ 10|$,1h@,&|$,`65`YJ1'^F 5,$*ahnON:/Q'6%??0 10",
  "78|4|&w}1&`WtLo 10|J>>tFFFw 10,qUX[bY7B 10,$i*{uVo^L 10,$qF@VS~+o 11,%(;o>RSvs 12,%SY[u76)( 13,&hK3sdlbk 14|$,e_yw,)N8,&|$,&82MZ4rw^kW97> 10,$ioBgu*eMC?*u>u~XQS%x@ 20,&Jsx{2?8Qo:0>Fe.Xqr:>~nx86]qw 31",
  "79|2|'F~=x`|CcD},co>E,&vu< 5,%$<m 7,$(M* 9,XU8 11,CY> 13|$,$|$,)^]SKW",
  "79|3|$II@e3MVz|0xh:wm9,=1/&RXr,V@oCMVU,)J{&(3g 4,)~={1E6 5,+8>][jV 6,0+l2qa. 7|$,>ny,&|$,Q8{O<142=zI,pAC$ugme{gHAqVD& 4",
  "79|4|g6R~kAdTd$ 6|*)<X3+1AN 6,3Ad*WEIsZ 6,BHD7m'cLD 6,CzGU:h}r. 7,G@k*VI`Q2 8,O(UTg8$j: 9,d7f9m#S`{ 10|$,oxa9g,2+X,&|$,d&shXUbDHhql[MV 6,0;/LK}/EA%5xb*>+]'df2fy 12,%&UZ^&nkQANz2'}NTVC(o}>o@T@*1@V 19",
  "80|2|im0k 9|(I* 9,%ee 11,$FT 13,dL 15,Eu 17,70 19,/g 21|$,$|$,$4%). 9",
  "80|3|bU+J}g 14|(o}{( 14,0lw'e 14,1(*sa 15,1WTtX 16,2_wAH 17,5%Vn& 18,:XFD@ 19|$,$]o,&|$,$E*DJIsG$ 14,&8TN{w%X{lj)y 28",
  "80|4|*}LTm}W6 22|r_vGA> 22,$i>]`a: 22,&[]wbWL 22,&mDyOI_ 23,'8G78H: 24,(3H/nNs 25,*Z`jdGk 26|$,>{Xw,+.,$|$,%a(2{GBOxI^> 22,.83i}`qvpAXN6M{zN 44,.hrF:8gf~)QNmhn`fP:8cXa 67",
  "81|2|'X1NUO|E<B),f}/+,'/@] 5,%/*m 7,$.{u 9,Zvy 11,DtN 13|$,$|$,)}Ek(p",
  "81|3|$Pq6qGQir|1j{qOfj,>o`'.cY,YiCG]7+,)s$qq?D 4,*MZxZs~ 5,+gBtx8* 6,0f{%mQT 7|$,(>w,&|$,.^f0(#;7<O',zYuv8n)hkuOgd.w8 4",
  "81|4|k{<b&z;YmN 6|*b&V+cv&g 6,4VC{nB/js 6,Dw.UYdWk4 6,FX>?)OD=N 7,J2p$/iP.{ 8,RFMtCk&FB 9,h^^a5A~mB 10|$,s5ljg,$8D,&|$,k_ztfpzCZ6wuv4. 6,$8'zs:D2%9~GWkf>)g]bl#m 12,%W9DWp$4H9GRY87y4+{sOk]JR@d3l$F 19",
  "82|2|'aq*uf|F(Z#,%*+T 5,$'k~ 7,T^e 9,>)* 11,2ji 13,+1. 15|$,$|$,*2Ri0#",
  "82|3|':/z6OT{ 5|ID7lWo 5,oN3:)H 5,q#>/qT 6,t22C9L 7,zgDY5m 8,$00aAye 9,$Qeugp< 10|$,2G{,&|$,k5[L9#&nX> 5,$H}4:eEdEIE?]0Kq 10",
  "82|4|'SMBsj?R?g 10|Q#{XOFbo 10,$$1(HV?9R 10,%)n#$Q8jm 10,%5:txSQPg 11,%IS7*uFc{ 12,%y+M%13i2 13,'@5(S4~hZ 14|$,8dS[$,)kR,&|$,$2H7Q3EP~fq'4T> 10,%QLeoAkn8i'KZQF[NPB+h: 20,(L=Lfo)>nBoCPJIn4}yvO**>vbFiw 31",
  "83|2|'j_e]7|FrfS,j6m5,'A2e 5,%8/] 7,$3Z* 9,^C@ 11,F7w 13|$,$|$,*Ap{ap",
  "83|3|$XX(s6B6j|2`X%4oz,@Z~:>XA,^ES)3UM,*Bm(YUZ 4,*ye?{W( 5,.>;AZlJ 6,1H3PL'{ 7|$,@/<,&|$,YOJlV`5+nHb,$+%qmH6[mq<ci&67i 4",
  "83|4|p}}OE6sy8> 6|+B3r(Nli6 6,5rh[}*+%2 6,GYVrx4Fpm 6,IE<5KMasg 7,M3g=%J@0Z 8,Usjz``O%: 9,m?4jhW[hJ 10|$,5+}mR,)H,$|$,4Z?3AG6oDPbmiUZ 6,*Fu`euwq9}aEP##zD?~%SH 12,$)X.*K]Wcj24lB{GZlf{zrg*4TQ4YFq 19",
  "84|2|2J<${ 5|$*G~ 5,U$T 7,=Am 9,1OL 11,)V< 13,&Ya 15,%/F 17|$,$|$,9^$2$ 5",
  "84|3|VCJD)>N 8|'q3q~k 8,.m)1bu 8,/#gPIH 9,/Ix;3i 10,0=b#vy 11,22^PH0 12,6RJA;i 13|$,)q_,&|$,'ciu8w'QT. 8,%6:Ij3*H94Xs?Pa 16",
  "84|4|?a9;Q@8#g 14|%}>iDdh. 14,)&/[5IGR 14,1Er%/_BD 14,2#)1CoJF 15,3CW:>ZpR 16,6JusP$l: 17,>BfW;uA: 18|$,(1)po,&No,&|$,$j#?N:Y[?^)kuw 14,QoUh:_w6;QHo.m1a9V>o 28,1szmpO.'noARUd^KR+goNVlje(w 43",
  "85|2|'}T&3p|HRWC,mQE^,'SJT 5,%AE< 7,$8B] 9,`n@ 11,GV_ 13|$,$|$,*b)+=W",
  "85|3|$aYE#IW/9|3X^?J^Y,BN;dOfb,b0`OA?M,*nDt&i0 4,+M^>7=y 5,.q))4Z@ 6,2*JWaEy 7|$,@hw,&|$,_$@Quax2L9I,$9e'?:xHT#8Ma#KgP 4",
  "85|4|v<Gwt96eBo 6|.$kB'dQ46 6,7<5i7M$gk 6,JK<vVVd%L 6,L@rP~D#Pw 7,PD'6+)#hR 8,YX+$]wj'( 9,r4z*5>Vu2 10|$,yu(*6,3(N,&|$,~7V[vJk)yPQa[mw 6,7f~Y~8^bpp9E3T*0PG;f(6o 12,'%@I+@vR5`vYXsYq)XNHZ5VlWAz+hBw 19",
  "86|2|(*Zd~#|ID=^,%>;] 5,$2wu 7,Y<T 9,@KD 11,4$i 13,+mN 15|$,$|$,*qz#AM",
  "86|3|'g7HUnO4 5|NJ+A8q 5,ya9@;$ 5,{D%8{( 6,$#kMFrs 7,$*{c~XJ 8,$<XdGY2 9,$akitz2 10|$,%m0,&|$,5B4cST)h2k 5,$ltw9yFXXl<lhk;X 10",
  "86|4|(5Rv}s<SgN 10|XX{>ERtN 10,$5L75L+nB 10,%K&RD<5xL 10,%UdB#T9Y_ 11,%mWD<]YGR 12,&Hi_@_m8B 13,'vvMv49aR 14|$,:HY/o,kT,$|$,$Ka=[25'Z4(?/h. 10,G5O^jYZ+_8rJJ#nG]P)$4 20,%o/R_t_A1}]6fbBe>vIKTUGZ;I$qa 31",
  "87|2|(5jI4G|J6pS,pslM,'g0* 5,%Jne 7,$=4T 9,cCy 11,Hx_ 13|$,$|$,+'%1r%",
  "87|3|$iuUMsqij|4U99^`Q,DHZT/_A,f((fC2v,+AeWyiV 4,+~I+?u6 5,/Kn>2dN 6,2kk@JR$ 7|$,AHX,&|$,co?'JZ0qCVQ,$GhsX&C'x3J$]Krl0 4",
  "87|4|{m;Z'CQjF> 6|.h&$2D>nN 6,8fwWi&mq( 6,MKjA+Mume 6,OK`I`VCag 7,SeA~::X%B 8,^N}5(_[Ps 9,w?Yui6Ows 10|$,~D4o_,3Fi,&|$,$.<YbBPm1'Ds#tR. 6,;(w]m(][jRDuK3ov#<VK+;P 12,(#VzVmxT;MhuneecgQsNxc%z+$'P?]V 19",
  "88|2|&^H1s 7|?3] 7,23] 9,)`] 11,&I] 13,$k] 15,}0 17,WF 19|$,$|$,(_xqV 7",
  "88|3|)s^ct*] 11|b`^L0 11,$GS5)F 11,$IxEls 12,$Nr@fs 13,$Y3LMs 14,$pPdEs 15,%K/7#s 16|$,=@,&|$,%Btxc0o6B 11,&pl@JN}ov4YcwP 22",
  "88|4|$u`p=?iAF 18|82ZQPFF 18,KiqqLts 18,uJ4M%A] 18,y@e@m:F 19,$&^f:uts 20,$;ZAL*gs 21,$lep'8ms 22|$,=QI(,1@,&|$,ZEA=7'6GU.fJ 18,nCPheWX'tF%h8Nv^&X 36,J`yomi4W^pL^V47M4.FqbBA@$ 55",
  "89|2|(HFp^p|KwV),tC+^,'z;D 5,%TP~ 7,$B/m 9,ex8 11,JBw 13|$,$|$,+Ie0K7",
  "89|3|$rR*OKpIz|5UJF:JQ,FJ5l[nr,j2$wNn^,+pwG*HT 4,.U(y;>D 5,0'U0)5] 6,3S=f[Re 7|$,B':,&|$,hyHQVt%e/VQ,$W=DUFs6Eg5FAT[?0 4",
  "89|4|$&]A.X#mbB_ 6|/S'6R#*1. 6,:?:cz5Z#2 6,P[^]~w1me 6,Rg8$_;cd_ 7,W=3iRE.ns 8,bX'K[v{3k 9,}`hHI6SnJ 10|$,$%s?Aw,$]k,$|$,$9<>SGG/:jTwMw[w 6,%sAgptptXlU[;H%FW@Eb5WB 12,%(rFayrtx$A)^eFe<XI%%/`8PVk1>Lq 19",
  "90|2|(QnXwv|Llcf,%Q=< 5,$<PT 7,_.4 9,Bu~ 11,5@H 13,.R. 15|$,$|$,+ZB{Mn",
  "90|3|(=V2m%$w 5|Sx8.m2 5,$)j&=/< 5,$+Z#fhq 6,$1C$+[a 7,$91<W^q 8,$J$iTuH 9,$qveT:8 10|$,3b>,&|$,$*f'*3<~/nw 5,%>Z]VALe'po:uPJa 10",
  "90|4|(vT`W00EF. 10|b+@TRKi6 10,$F[/+0ywJ 10,%o%p8^JD4 10,%{&6f<54w 11,&;bG>O3QB 12,&vv=4?M{2 13,(Xy&bUC>c 14|$,<3_EN,$(L,&|$,$jxP].x+f]AF%G> 10,bXy1IG1#ysB#RvtuV7@Ie 20,2%:*n]M<r%.EE[odTY<*Uq$~4fc$w 31",
  "91|2|([DCX7|Mbc},ws<5,(4mD 5,%_G* 7,$G4L 9,hW0 11,KiN 13|$,$|$,+l2&~/",
  "91|3|${JJ=w3AA|6Y?=^LI,HS2YIhz,nHo3{#M,.H#V6Qc 4,//_(&@{ 5,0b=gL/R 6,4=xs4LZ 7|$,(xX,&|$,3Nfh$FcIh{b,$iG*sn_g$#F4Zx]C8 4",
  "91|4|$.fD+Qmnf#g 6|0B{HDsFHV 6,;yK:5}d[2 6,S}LAYLDf~ 6,V9.>IF%[o 7,[%2R(ckt2 8,ftv]pm%Vs 9,$'>(SaEBp( 10|$,$)NIV$,4%D,&|$,$E<^j`lB`@&R5`qw 6,CAyu6;>`Y]d3]TYB.gJ&/{~ 12,*_'@k]Ax:{UfK_EuCyF?Y%&Ct2<5:x> 19",
  "92|2|4gxo2 5|$?Dm 5,_SD 7,B.] 9,3u< 11,*l* 13,':P 15,%N6 17|$,$|$,=e]{> 5",
  "92|3|c5JW;lX 8|)9Q(ae 8,1XEsR: 8,1nC+>V 9,2@4Dc$ 10,3AJ:u6 11,5R;Lv_ 12,:U;WDw 13|$,*Q@,&|$,)MeG9ScJF. 8,&T2~^%*[Ze:*b2H 16",
  "92|4|Ga{z[Ax%g 14|'&x28fzo 14,+54qJ2#s 14,5h4AGHjm 14,6U)jh{8g 15,8:9DxV:: 16,<)uhbNNc 17,EeQ)x+*c 18|$,)$ZN_,0,$|$,%eOr*^7b~ycbdV 14,%ls.(f&/:=g;KOqLq0H 28,/.IYIogX_uzy8vt^:b%nmB7_b40 43",
  "93|2|(obu}O|OP>;,{P?+,(Hl* 5,%iO~ 7,$LBL 9,k;a 11,M8> 13|$,$|$,.5@tSh",
  "93|3|%)_%+3LfI|7awP;;',Jd^~wy9,rokW(H5,.{#C'va 4,/e5^^qX 5,1C(>lWq 6,5(lj$D8 7|$,CBV,&|$,t/5L&##3tXb,$}8A5%W7mPkQ34MFa 4",
  "93|4|$501;3Qyt}6 6|16yE#r@j_ 6,=bjfy=bs( 6,WSih)$=HT 6,Yuw.bZ=46 7,_{t.2GvjB 8,kK6O1H<x: 9,$/35(ez&TR 10|$,8].?k,4C_,&|$,?`~ncpl57xFq>uR 6,HHTE*mbOG9SElqGiSJ%n'FV 12,.H2(B?+1Wh$Sb>/08XmvlBRtPTO3D:V 19",
  "94|2|(yPdfM|PHr=,%f2L 5,$FOu 7,d2] 9,EO~ 11,6_a 13,/:$ 15|$,$|$,.Fa`U+",
  "94|3|(q><vP9q 5|Yv8=M4 5,$7lp~'( 5,$9kPly_ 6,$=p(:@N 7,$F=<A:_ 8,$XN#?z6 9,%(0kXh$ 10|$,4Ay,&|$,$<SVl*%Hl4> 5,%sL.O0eq2*R=/%[@ 10",
  "94|4|)duH1n:3YV 10|kY;z&Gyg 10,$YkBA5%;B 10,&=*7jtGG< 10,&JS#C4Bh_ 11,&h3?f*5HJ 12,'Oo:rZg<2 13,)AY=0C^fk 14|$,=~dCw,*hH,&|$,%5x}He>^3OMc`vV 10,)Vz@f~M^Z='.G''zcuH598 20,8a<H7j$24]]_3$<PHub;Q#RS9b{mw 31",
  "95|2|)(GSp`|QB?t,$$56E,(^7T 5,%sle 7,$QYm 9,m~q 11,NcF 13|$,$|$,.X8a(/",
  "95|3|%55C1#Cuj|8mFVPD9,L}n+XsA,wL69#d^,/Uy}IN. 4,0Bew(jg 5,2$vw`^F 6,5ruM(>. 7|$,C}8,&|$,z6$%nFb#A?9,%7uz1a'0'L(a'U'%@ 4",
  "95|4|$;nN?3}?u]N 6|2/0'oO]>V 6,?SX6ia?ek 6,[=75M(Hfm 6,^k<<OHCqF 7,d0}@2Lruk 8,p6SThkJ9{ 9,$5?jYEG;h{ 10|$,$2q^8_,$g8,$|$,$aX}>2E{9ZRqO[IV 6,'W~gdgii=O+/OFkEDU[H[(y 12,&o[IGYEwphetfSrvh`Tpmf~=[I@e*t& 19",
  "96|2|<C_J 11|$y4 11,}* 13,PT 15,;< 17,0] 19,)@ 21,&_ 23|$,$|$,I~O> 11",
  "96|3|0^]_YL 17|$7%Cq 17,%J}bo 17,%Nt2c 18,%Vq$s 19,%hIQ( 20,&3)Lc 21,'*SA( 22|$,&L,&|$,Vzg)f9> 17,0QKH7;:`Xr<P 34",
  "96|4|p=>EnFo 26|+o4Z<6 26,6qyQ.k 26,ITI<?L 26,K8'=aw 27,Nk8%GR 28,VnoG'( 29,kpoZe2 30|$,+vZ6,PT,&|$,+`][mu26[_w 26,XY}7jz?2}2YFXhu4 52,&P;X}>XVQ'`u~6[@[R'b6w 79",
  "97|2|)>M84h|S7ht,$'y{#,(s'e 5,&#B< 7,$V{T 9,pka 11,P6g 13|$,$|$,.}rFW7",
  "97|3|%?&o^=Q+z|9}g&j=j,OCm{n'r,}9C;'^^,03tf%~] 4,0}?.=y~ 5,2etlVFm 6,6d<z9>m 7|$,D[s,&|$,$%[;h29<OO'I,%NYXkzJ@D3+{FBTR8 4",
  "97|4|$Bo1~L;c40o 6|3)_a>t`no 6,AN1+>RRr2 6,`8Dm_P&ie 6,brgL(}1ug 7,hR'jUg2T( 8,u6U;o(N42 9,$;eSS%=.^( 10|$,$6_g`6,%>&,&|$,$q(Zz94;@C@MLX5w 6,)o[6QJkW8MHcSuMXng#R^(i 12,3&w~WD8y@rO'mS04?Do(/m$jBRm_bLw 19",
  "98|2|)H]*G^|T3j=,%zt4 5,$Pu~ 7,iIu 9,H4D 11,8'X 13,/~6 15|$,$|$,/5{*W=",
  "98|3|)NQlo^5Z 5|aEfw?F 5,$Dly@I@ 5,$FyhY;4 6,$KApWju 7,$TIv8;D 8,$hzW6o< 9,%<O#{T* 10|$,4{Z,&|$,$N6FVaWt=1F 5,&XtIrD73(&Wvh/'0 10",
  "98|4|*X~}SH_jYV 10|v3?8c;{6 10,$p.r1sc=R 10,&iOi'fCQL 10,&xN0CP_W_ 11,'??}<xq>{ 12,(.pDT0Q*s 13,*06M0jyJs 14|$,(FD$:,t{,$|$,T.6V*_I%5K).HZ 10,}Wu:D&t{_u*dibg]gsVgR 20,.i@CSyK6M8rRiEWkKQEp5l&:#]iB@ 31",
  "99|2|)Rsz{h|U0_;,$+lZ#,)/A] 5,&0)] 7,$]L] 9,s^0 11,QfF 13|$,$|$,/H;%)%",
  "99|3|%I8znnTWQ|;7)ORUQ,Qlke&{Q,$&6SgKu#,0lqnaBs 4,1^xI>:s 5,3M%)#ss 6,7Vy@LJs 7|$,E<T,&|$,$.H']&^/C6E',%hKRgmzA<N~BnL2n8 4",
  "99|4|$J2~17R]oMF 6|4*b^vuH2F 6,CQhB7vShs 6,dEpeI`<^] 6,g3}8~@S>F 7,m.g'y~Chs 8,zKuwC@_2s 9,$BJ/(hG6Xs 10|$,$:RpoV,5@T,&|$,%&q9ql6j]Q)FM&sV 6,]JKP%Z7lFpaQ4b@QtSC~1Y~ 12,6*(sb$X/CqA7VJ$^SyzcA*dgYZ[:ij. 19",
  "100|2|7;_Ek 5|$T&m 5,ite 7,GA4 9,6Su 11,.1< 13,'xy 15,%p> 17|$,$|$,B4ejw 5",
  "100|3|pg[z53c 8|*pa}4F 8,4oPz7X 8,5/#i>u 9,5a{[u4 10,6qb@r< 11,9G:Yn] 12,?0uhp* 13|$,+1{,&|$,+a<FHdL5^F 8,(PMIJHH$2P^Dr?0 16",
  "100|4|QAZgXxa@N 14|(E>kO_;> 14,/pz7~Uc{ 14,;5&TcjC~ 14,<3tb9~9N 15,><:~1j#s 16,BzPDEV~R 17,NU[O*`Y( 18|$,){0o>,'/J,&|$,''tyiSjyT6VGQ$ 14,$hvqTWBHaRV%V2<a%XM': 28,i:]g?HxOIqSwRWJW'M]JY_`(HN$ 43",
  "101|2|)haj9`|W*{},$1f.E,)E%< 5,&;%m 7,$c&* 9,vT8 11,S>> 13|$,$|$,/nEYUW",
  "101|3|%Sg4wO.Wz|<NMK0b9,TCtHc/r,$+D'mJ4U,1MtS+BP 4,2Bb((Sy 5,47BsT8@ 6,8LzU]gq 7|$,QV,&|$,$ZU/.;Q{RdY,&(XkQeLnB3M$7H(I& 4",
  "101|4|$QmnV}*BgE$ 6|52F]@zGtN 6,E_g>Aef]Z 6,hg>uDHyZD 6,kbZ.)1Ad. 7,qxaW(m2S2 8,$$x<c2^NC: 9,$II9;9b]A{ 10|$,$>Lygg,'4,$|$,%;'VfedT2ygsb`mV 6,5'lMfEZn47b=)'nYhe}Iem 12,)uBIoRo6@p}c4&r$$8:@r$f.0vTMM:q 19",
  "102|2|)s7cvM|X*Jf,&7OL 5,$[hm 7,nt~ 9,J{* 11,9Q0 13,0i_ 15|$,$|$,0&79TE",
  "102|3|*0BmSrxm 5|hBI2N8 5,$RmY+Xw 5,$U0';F2 6,$Yo[qrZ 7,$dZJ;TR 8,$yT[hZB 9,%O}IZ^{ 10|$,5[<,&|$,$brr^7{H_vw 5,'KZ~{pK8OOLvYmfX 10",
  "102|4|+U:@nN0jD_ 10|$&s1.tR6$ 10,%.g3w>V9B 10,'@USvCB<u 10,'Q4rR8([N 11,'uK5eJN9B 12,(l=;3Hr2s 13,+#+c9:V*R 14|$,AqmS>,+G~,&|$,&:YJp_%Pdg}2y=. 10,0n0Z$m5o:I2j?Lx>KXrjuD 20,P'0RYr?@{r'njO21[.MITfj`B@SY. 31",
  "103|2|)~o^zO|Y*g),$5fO+,)[2] 5,&F6m 7,$heu 9,yOy 11,TrN 13|$,$|$,0;9.$p",
  "103|3|%_Xy3)pEr|=j{L&6j,V~<06#Y,$2c7V:5+,22%)'n. 4,3'W;Yag 5,4}sG`Mo 6,9ECdd?> 7|$,FUq,&|$,$=*sr624Fv/9,&H86n5R#cDk0&g=]8 4",
  "104|2|'thIc 7|IQ] 7,7Cm 9,.<u 11,'fL 13,%Me 15,$Aq 17,hw 19|$,$|$,*s}iF 7",
  "104|3|/=;d#Uo 11|$+</q2 11,%72yC~ 11,%:M$9a 12,%A3mF8 13,%O*(4& 14,%mp3kX 15,&X/p3@ 16|$,'9_,&|$,[o3{fV;}$ 11,.?w7_kPZ43uw.@ 22",
  "105|2|*:DX27|[/xS,$9me5,)rde 5,&QX] 7,$nS* 9,}P@ 11,VNw 13|$,$|$,0bnTNp",
  "105|3|%jjdhMG7j|?1b(^[z,Yf'z{/A,$89?+1[M,2q>d@]D 4,3k^8sUm 5,5kahvc4 6,:@1nY0e 7|$,G6R,&|$,$E%=8+*8<myb,&iQD'wJ&;$A;%n^gi 4",
  "106|2|*E;W>v|]2n^,&Mx< 5,$h&D 7,tXu 9,Mr4 11,;#@ 13,1WF 15|$,$|$,0vH.LE",
  "106|3|*ntCzZV. 5|oms)+2 5,$br(6ym 5,$eC]y&@ 6,$jH]qI8 7,$ts$I{a 8,%2:@PD0 9,%eb&J18 10|$,&Lk,&|$,G1EeG0SB@Z 5,(LMlp35YD0'}E~E& 10",
  "107|2|*P:Wlp|^6WC,$={n^,*0cT 5,&^5< 7,$tJ] 9,$$U@ 11,X._ 13|$,$|$,112uvW",
  "107|3|%v@xxMFD9|@U`pENY,]VJ#Kyb,$=zZRF5M,3Xfb]Ys 4,4Uw4u%c 5,6[j0m~( 6,;=Fw7?c 7|$,Gp4,&|$,$MEvbn96y/1I,'3]_^]_O<AHvX{i_P 4",
  "108|2|9yG^s 5|$kK~ 5,u/] 7,LzL 9,9FD 11,/Xm 13,(c& 15,&:_ 17|$,$|$,G#=Xw 5",
  "108|3|$%1)N;LL 8|.eCd[8 8,8Ye92o 8,8w#`12 9,9WWl[s 10,:wb6bc 11,=miM6k 12,D@Hlgk 13|$,+k],&|$,0HYPr}=Cw> 8,+=Q78YeuG_dLW#H 16",
  "109|2|*gP]wG|`@^S,$B7lM,*H/* 5,&i~e 7,$zKT 9,$'_y 11,Yi_ 13|$,$|$,1Y97C%",
  "109|3|&'7*wvM'j|B$#B]<Q,`PQB'#A,$CtKx5Xv,4CG;iW@ 4,5CMB]{y 5,7O6`tJ8 6,<=.&Nqi 7|$,HOo,&|$,$V2&:~AZEsVQ,'YlETL~kX4t(A''40 4",
  "110|2|*rhbT#|aF{#,&f:] 5,$sg] 7,zP] 9,Pr] 11,<V0 13,2HF 15|$,$|$,1nTd?=",
  "111|2|+#.hQp|bN2),$FS^^,*`zD 5,&v$~ 7,%%Um 9,$*n8 11,[Lw 13|$,$|$,2(&Kh7",
  "112|2|$G}ic 9|/X* 9,(@m 11,%b4 13,$ED 15,dL 17,FP 19,8$ 21|$,$|$,%>'%$ 9",
  "113|2|+<*xV7|d`*},$JwD5,*y9D 5,''<* 7,%+jL 9,$0&0 11,^3N 13|$,$|$,2SXZ2/",
  "114|2|+Ge']f|eipn,'#IT 5,%$s] 7,$%[4 9,S}L 11,>3X 13,3;_ 15|$,$|$,2i^&++",
  "115|2|+SK5)O|ftN;,$OGx+,+8x* 5,'5d~ 7,%4.L 9,$3?a 11,_u> 13|$,$|$,3#rcSh"
].map decRatioRow)

def ratioTable : Array RatioData :=
  (ratioRaw.map fun ⟨r, d, M, one, rNum, rDen⟩ => ⟨r, d, M, one, rNum, rDen⟩).toArray

theorem ratios_ok :
    ratioTable.all (fun e => checkRatioEntry e.r e.d e.M e.one e.rNum e.rDen) = true := by
  decide +kernel

structure EarlyRootData where
  rIdx : ℕ
  h : ℕ
  A : List ℕ

structure TripleCertData where
  k : ℕ
  q : ℕ
  d : ℕ
  e : ℕ
  P : List ℕ
  g : ℕ
  rho88 : List ℕ
  early : List EarlyRootData

def checkTripleSelection (tr : TripleCertData) : Bool :=
  let bd := bookOf tr.q
  let cov := coverage tr.q bd.z bd.u bd.d
  let okEarly := (List.range 36).all fun t =>
    let er := tr.early.getD t ⟨0, 0, []⟩
    let rd := ratioTable.getD er.rIdx ⟨0, 2, 0, [], [], []⟩
    let rMax := (List.range 10).foldl (fun m j => max m (tr.P.getD (t + j) 0)) 0
    decide (rd.r = rMax) && decide (rd.d = tr.d) &&
      checkRootSelection rd.r rd.d (cov.getD t 0) er.h (tr.rho88.getD t 0)
        er.A rd.M rd.one rd.rNum rd.rDen
  let okLate := (List.range 8).all fun i =>
    let t := 36 + i
    let rMax := (List.range (44 - t)).foldl (fun m j => max m (tr.P.getD (t + 2 + j) 0)) 0
    checkLateRoot t (tr.P.getD t 0) (tr.P.getD (t + 1) 0) rMax (tr.rho88.getD t 0)
  okEarly && okLate

#print axioms ratios_ok
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelectionCert
