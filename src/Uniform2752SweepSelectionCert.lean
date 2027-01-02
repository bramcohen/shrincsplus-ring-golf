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
set_option maxHeartbeats 800000000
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
    let d := if v < 44 then v - 35 else if v < 92 then v - 36 else if v < 124 then v - 37 else v - 38
    acc * 89 + d) 0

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
  "47|4|2yQ~J[Ddm2 6|$8_Oow0<} 6,%Q5$#c~-Y 6,(5CswR4)k 6,(W:Y[DR{p 7,)JCVnhTA; 8,+V)D/N1}' 9,2tj}8].rE 10|$,AlcP`,=],$|$,(KN$DVtdxQL`N*: 6,z6WAaVn[Bm[IF*od8Gd20 12,LvdJ=]X{;:-ZTZEKx.1kW4mmh8[6A 19",
  "48|4|$uGErsuM 22|20I?Jf 22,@ip;a} 22,`Wzd2; 22,du62W; 23,nW>fLJ 24,$+ZS`%6 25,$tZqcJ[ 26|$,%0k$,W,&|$,'KHS69D$L/y 22,%i;J(&nl}7TyxQ(Y 44,:zOWKS=bVj43=#=E9}D_Mi 67",
  "49|4|4W70/&$io> 6|$G`2fi>.O 6,%p^3:6E)M 6,(u&doe1RW 6,)@^Zx46YZ 7,*;iizEU`r 8,-Z(Ui}HJ? 9,4Nq?u(J2/ 10|$,CrT=q,[F,&|$,)N*J01sbZwew:). 6,%WFG5&bchXsXH-uxB/PxrN 12,$yK)^l1fN~gFZ-iB;t5)F7n]IO~.7V 19",
  "50|4|$*{d:*Wa@q 10|+>2<.QWd 10,4rX2M_jZ 10,Fv1LED/O 10,IF2W{I)] 11,NuO^JF(% 12,]S#JVD#Z 13,$*@fDnOo. 14|$,+8_`<,Lj,$|$,-km$&/j~p)avUl 10,fE6EA6t3JjKIYV}1;r`o 20,$OCYTz7_9+M`QgJ_i-r'$Nj9q#hd 31",
  "51|4|6@ecM<j6W6 6|$X-x7g2Y4 6,&8#5}HkAl 6,)``+aN=T@ 6,*084#a?-_ 7,+3s}Nl2$5 8,.fn~P`@tt 9,64(L=x%l$ 10|$,F#4%(,+Gy,&|$,*_Cp](c*%i6->jy 6,O*B-b8:}o(zMov@u8eN.r* 12,%eKe7.j1Ec}9rbm<6[:tb4IC1R]t&+ 19",
  "52|4|)bJ03):C% 14|X.2Z74i 14,$4{i@;@` 14,%M/cP@:Q 14,%]>qyjn3 15,&$)$c9c^ 16,&xriv>/] 17,)]4+522N 18|$,%55^a,%0O,&|$,4);>1bk5@E%6L 14,$N#EA-]E8_+y5^VTotKm 28,/~x:4^Rgv%RfW'P[H&q^:#&}[( 43",
  "53|3|S9^a#%m$|&mx$y{&,*gn0?:Q,3z<nK1l,%.+nQ.K 4,%DpZ^'x 5,%yoUnu5 6,'HhwtMk 7|$,5).,&|$,.=>tY1;vgSY,+DVf2%E`WGoXnwAe 4",
  "53|4|85T}@bK`+_ 6|$k*KT^yyG 6,&]KM`/.&[ 6,*QW(v/*Yh 6,+%BxM-ri/ 7,-3)$[6q6l 8,/zia@EOqU 9,7~o3L1o@) 10|$,$KqyE,{7,$|$,D)Uwar%9'PMes5 6,)-dHmkugO=w#3<ei)XW&2~ 12,$:pCRe5J1`):P^}g{G<%NG^cP8Y+O0 19",
  "54|3|$Sh6P&21 5|/2AnCA 5,:^E;5n 5,;>wH<: 6,<`ZFfM 7,?Z?-xA 8,F?}WJm 9,W$QYnk 10|$,+bV,&|$,36R-/uLB-K 5,0h4=+z.iEF>6v#] 10",
  "54|4|$@oA1m3F'O 10|.T7fY.#q 10,9J9LY@eP 10,P=$nLwtS 10,S<t@VUam 11,Yx$oBp27 12,k1Rdx'&` 13,$?U(~My9= 14|$,-AEPs,'Jz,&|$,1VOXrSZe'dgPVs 10,.iEB>=t%U)qc]jRAD$;YT 20,+T_5telOm9vtj2<t{mB($$uCcdR- 31",
  "55|3|W1)Z9+vo|'6xGA*P,+TV<*OL,5WepwQ6,%@usyKo 4,%Y7:xMr 5,&7R96S[ 6,'hs1vfr 7|$,5c0,&|$,/[#3*zN<L?V,.&`7+&V<xd=u'M+h 4",
  "55|4|:657sIWYc@ 6|%#`Txqhki 6,'*0h]&0r3 6,+J/QMv`1; 6,+~EEo8J<h 7,.9bSIt[>( 8,1==IwxLmX 9,9x[$.;MW] 10|$,JLp@P,$=p,&|$,.U6pLTcIqa7?Y}' 6,-ytHh()ZJ=P/J5*(L;Tne~ 12,(3'FUDL#/(=Qg0)8p6;Ol6ovFuwu>t 19",
  "56|3|%?_Q)?{ 11|5+.W^ 11,F`&i5 11,G^=~y 12,IaCU4 13,N&f#W 14,WyO?' 15,qO$Lf 16|$,L*,&|$,$5.+8+Ic% 11,AR@_bq'jKf@}I 22",
  "56|4|P}:j0+A. 18|'-aL]z` 18,+C.`}F+ 18,59Rv[38 18,6F6m/cg 19,8v1mE/; 20,?&K:+'J 21,PGEDHSw 22|$,[*oU,&k,$|$,B`#[8FO`yx#: 18,$CV'M0Cu>TY3WY%J^4 36,2T<+2j--~H9~Fj-*-N0khy40 55",
  "57|3|[:=OM-3V|']7kJn<,-Ft[7*U,7?K~U5n,%Tu9CIP 4,%omJ4;s 5,&PR]t4& 6,(/OFOrw 7|$,6A2,&|$,1)crORhN[P9,/}Y*+w}YTS#M.Doh 4",
  "57|4|<C3]]KO?vj 6|%9z@Z@W2: 6,'V=>*f]$x 6,-Ic2i#hXo 6,.&aoW;xjq 7,/H1#i7rL1 8,2cjqg1e<n 9,<#r;dI<lB 10|$,Ljrsf,-Bs,&|$,0?;x1uqdf.`zu}s 6,}dp^wj`[T<QXXsl5YvKO*T 12,*%8Z;+wJM9uD<Y<^-51&a2A@FT)H^- 19",
  "58|3|$kW~h.mN 5|1OjgLB 5,?COu<o 5,@-UhL6 6,A`T[Q3 7,E#x{M# 8,LVJ/f; 9,`32?g2 10|$,-@X,&|$,7;O.AilOah 5,632ZqV1gsey7%pK 10",
  "58|4|$Xdfzt)*B9 10|165XHaZ3 10,>nKH)4~- 10,[Cs([x'D 10,_yNx8$eM 11,grQ-VL5r 12,z{Hr;zNx 13,$VXO`/Fzc 14|$,%+j:u,'gx,&|$,&bK0q1IauhB:ot 10,5)''@J>O45#d57):)bt1X 20,3k/C1(8=YrQp)&Ew'N)3.}AL'QE. 31",
  "59|3|`UdA*%I)|()qMO8Y,.=ybgCK,90e5~X6,%k-}yyj 4,&+a5wpL 5,&ksj14P 6,(Q[R^'E 7|$,6z4,&|$,2`(l'eBPy5i,28=bk5[fPf9V8mf` 4",
  "59|4|>^%FFT7uRS 6|%Q'&eT<M. 6,(+'d.e:9] 6,.P_Z`LeA- 6,/3_O'ynqA 7,0_nhA`N'( 8,48bHplfj] 9,>7&~DHBS0 10|$,O3cF},+b,$|$,2=z6t)n-=HwHyO. 6,$-_YYqaSBKphQf&h~)xm{. 12,&1u>Dt?fCT>7s<8)CoN@'xfQTGV?K* 19",
  "60|3|9NtjZ5U 8|$p>APm 8,&f}WK~ 8,&ow=O2 9,''J726 10,'Ox.w/ 11,(Ow0-> 12,*xmz*x 13|$,'ml,&|$,$B{=/;q1]u 8,Aw5>;FZL4e6==Z 16",
  "60|4|-aN2+0*;_ 14|vl<uAY[ 14,$r/WmivP 14,&p[c{V)J 14,'+FyfNVF 15,']<q/N{> 16,(w1VO2EY 17,-QlY=$-# 18|$,%iz&O,%LM,&|$,AfmU(T^$4W+hY 14,&cEF8mdap4ov3{#P4Cd7 28,L}xp]Li79]N{?eZ*/U%tH`9KuD 43",
  "61|3|e)j0OqO7|(TvaaCd,/9r~eYg,;*nIx$u,&&W8}z% 4,&Do^fZ) 5,'-]`:u( 6,(v@MFJ] 7|$,&v^,&|$,&<ga<j66pp8,4lwM8;ylwyYy1'6= 4",
  "61|4|A*=Y;@Y?Q} 6|%k%6JZ]Qy 6,(_^)bE[l7 6,/`G=S8RdA 6,0GbAUO{P_ 7,2$0v]kgYX 8,5rJ@'^vrw 9,@U[#s^L_< 10|$,Q]@p9,-{o,&|$,4SDR[&=/+wC[{;- 6,$SP6*0q-7_%3w*)YugqQj2h 12,0_{Y[TZ;/ro4&V2&L;ecM5zfr1.*6F 19",
  "62|2|%f_zE1|6@.#,$1n< 5,XCH 7,?.N 9,2PQ 11,+5% 13,(&= 15|$,$|$,&s]l##",
  "62|3|%)dj^sd$ 5|4.jfWP 5,D_}_^f 5,ER+~E5 6,G=LQk% 7,K'^{NA 8,SP~T>P 9,i+O?e* 10|$,i/,&|$,$pjN%-JP4A 5,=D'/)aG~UWbp8Gh 10",
  "62|4|$tsSWd>AWD 10|4A8Hn2*k 10,E1QU/-Kk 10,iAQYv&k> 10,mX%-lQO& 11,vvYln]qN 12,$35FJMAY- 13,$q`SK4r<o 14|$,/e6$/,*,$|$,<bWf5T]);Yz@ae 10,HO':/x(.?3@U.T($Q}{ 20,-HgpKoO-;zqoa5f5VPZUcJvkAE^a 31",
  "63|2|%mAlh-|6uqD,J2=h,%J*~ 5,$:r/ 7,`h5 9,Ec8 11,8`g 13|$,$|$,'#i5w[",
  "63|3|iluy-X7r|)'Mc79p,0:m&61+,=1&[&qM,&?A*bBX 4,&_Ap1y7 5,'Jm@O`j 6,)AZ-h6. 7|$,878,&|$,6;JcMm2WV+/,7h{0K8[r1AWNNujR 4",
  "63|4|CaQCb63=0K 6|&*~Rq5@S^ 6,)<9s[~@Os 6,0w?M35h*G 6,1e49<Xc1u 7,3MQM$;MmB 8,7[KYoI]/1 9,C'(tj30H> 10|$,-]1:-,.=m,&|$,&m1'AZ0]gNS5(h: 6,$tn{4&9W_[fFI9pzC3BF83> 12,4m$kSvk%&?alg7Ow-SFDJGXRm1cR{/ 19",
  "64|2|%kXM 13|6r 13,-R 15,'p 17,%Q 19,$B 21,h 23,M 25|$,$|$,&~t[ 13",
  "64|3|Su]Fq 20|'9]e 20,+Xsv 20,+mJ- 21,-;jN 22,.8V3 23,0FKF 24,5ZL+ 25|$,@U,&|$,6#CwC(% 20,$ff&h6n<o@n 40",
  "64|4|$FUkB36 30|01g68 30,<`_Y/ 30,Vn&OR 30,Yvx4~ 31,acqMk 32,qnsyk 33,$Czn&@ 34|$,$)Z0,2S,&|$,$_e{lzvG0P 30,LyTgNGS#i0>LgK 60,/C:1jaOM}vDz6vFb$Jn 91",
  "65|3|nhShA5Mt|)WWj>y9,1@t@8>.,?@^f#LK,&XG^>%m 4,&z5qg;E 5,'jKh.pd 6,)iRCiS9 7|$,8p:,&|$,8=oKYfc9#$H,;023)W76<A_C<~$J 4",
  "65|4|FK:cHJ:Gr0 6|&I'w*Qt/I 6,)x)'^gn_' 6,2<l;s0Zgn 6,30TuAJkbe 7,5%C4ZnqSf 8,9P4/Fo5.> 9,Ear~9^]D( 10|$,VfzWk,5,$|$,9sLuu<Xu1g9mg{: 6,&g$>h(AKK6ENA[J2=OG/S 12,*FC/w-oIdTa;_pKPvq/bbs>_'~c9=T 19",
  "66|2|&&roRb|8g/t,$?Ew 5,`4i 7,BXb 9,4>1 11,-0s 13,(Vg 15|$,$|$,'G6V2t",
  "66|3|%F;)&)>f 5|7(u+OZ 5,JY{k]a 5,KV`c*2 6,MUK>OE 7,QiP`Ek 8,[2c*NW 9,rnF[w{ 10|$,%.A,&|$,(xnd#NR0wl 5,FhD3#q-pM:e1/Ul 10",
  "66|4|%9Z:7O]QF$ 10|7z`i_EU2 10,LQ5?upP1 10,xGVD9U=< 10,~FKK_5aV 11,$.<l+z=}B 12,$H&z_FB`G 13,%5%O)a/lM 14|$,1$?ai,(Et,&|$,DVX>_dj]-5_wBK 10,K}&n])PslpaU&<J&q?%Sm 20,U)S7FgOPu7)Qjw1~&3`^)USMcY)z 31",
  "67|2|&.ta@k|9E97,O-q4,%fpf 5,$H{X 7,h&$ 9,IV8 11,:no 13|$,$|$,'S&fGL",
  "67|3|sx*XUa)1|*0A40Q/,2L;BpCK,AZwdP2F,&so$%x' 4,'<Mj'z% 5,(0V}Ijv 6,*8+-LXI 7|$,9N<,&|$,:N`yME/wrwK,>{U):{q-9O*idCD% 4",
  "67|4|IE+]O'u)H6 6|&i?S4Ek>l 6,*^?wAfX0F 6,3f=aHfw~h 6,4`6qgcPIC 7,6c+eIBXk~ 8,;P+SYVsKt 9,HNTG3DuIe 10|$,YF{r*,.vi,&|$,='-r:$6hHy4t;J: 6,%q@:AbkForfuBb_cw'i}NL[ 12,A$@h'q/e9b-z5CvvsUgs#;Ij9LVSY' 19",
  "68|2|+u`11 5|b7} 5,Br@ 7,3bO 9,+-) 11,'?D 13,%HQ 15,$M* 17|$,$|$,0{D:n 5",
  "68|3|@E$?aIW 8|%Wriv. 8,(8A?D> 8,(C`05? 9,([%&qo 10,)3Op7v 11,*HKH&2 12,.EFC%$ 13|$,(Kn,&|$,%'p0PI[LdQ 8,]8rMu/s2k.wU-) 16",
  "68|4|1Rd@s%a{^ 14|$E>wMP2~ 14,%k-ac*:1 14,(fT][;_$ 14,))OMu<_C 15,)lf#.'mE 16,+SI-js`o 17,14iBDd.Y 18|$,au<M,?F,$|$,.C=6<~3KT+UU5 14,xwsc9<;fnCdvAKzHa?? 28,M=obUFWbEA8QpxGJj}t5=v<HsM 43",
  "69|2|&=5YfC|:_{+,Qc6h,%uD( 5,$PB8 7,knm 9,KW- 11,;y: 13|$,$|$,'l91X=",
  "69|3|yA}M6#qQ|*ej2w{g,3^(]-]c,D&2R5Ap,'5_>0z^ 4,'Z3_^I_ 5,(R8$`nK 6,*cC:oU) 7|$,:->,&|$,<ob4)rT>^LS,C@Qp`-t~:271{q&q 4",
  "69|4|LN[.<ywQcb 6|'0qc52DL] 6,+H5<0w{Bk 6,5>5R#X1){ 6,6>YPNUQ)Z 7,8O5S7gkk1 8,=[_='>wg# 9,KJV{1:]pg 10|$,]-k+F,$Yn,&|$,@WIxF:s6YjNsZ&S 6,P;u{:8U0YLRZyG0hz/Za^9 12,Ih1ucdob{;]`+GzT0M~&v]UUj@SEPe 19",
  "70|2|&DNbBm|;@X^,$Mj< 5,gKJ 7,F<Q 9,65' 11,.1@ 13,)/L 15|$,$|$,'xYGTU",
  "70|3|%e@ChJ'Y 5|:Bc.yO 5,Q7XVVn 5,R>FL[' 6,TQZ6RV 7,Y5VZVr 8,dWU%[U 9,~Fi=U9 10|$,/6_,&|$,H<Q%W[)Y+n 5,Rr9Ih8n~SVC_+yT 10",
  "70|4|%]4FH:ZmZ; 10|<2+5@(Q' 10,T~_}M0)$ 10,$/iRdME`r 10,$5VQLZcM` 11,$B3G{sgWW 12,$`gMNs/~W 13,%UvG$8`O` 14|$,2E7>I,R*,&|$,NGkT.g_<eN#k'y 10,(G;N#77@?es_7#bCUU;7X 20,x+OUnf(9x3.rXOcOC^l}_p^jsM~z 31",
  "71|2|&KpRV(|;~'x,TD<u,&)=b 5,$WvN 7,oer 9,M]V 11,=*v 13|$,$|$,(*0B*(",
  "71|3|$#{_F`4ao|+B~~sGA,4tJa(LR,FW]+jAE,'RuXr%y 4,'zCX)(g 5,(vJs0@C 6,+5AcxXZ 7|$,ux,&|$,$+MJ8dT?Js.,H8hLgQS%YBHpG(zE 4",
  "71|4|OiI(NmtixT 6|'Tm~.lpG) 6,-7w=I7>5G 6,6zzLD3@7r 6,8'2&E^znu 7,:G+t^+&r' 8,?tA]#`R]9 9,NUNAKp:8t 10|$,_tG;c,$=5,$|$,DQA)ire-&`nlC~. 6,Mi(V)`>i052j02Lf?m}((E 12,4<bV{i5d>-HIkf/VI47r{?w#yp8[.B 19",
  "72|2|%LT'K 7|51M 7,+^: 9,'F^ 11,%;B 13,$5b 15,`D 17,Gc 19|$,$|$,&]7Ki 7",
  "72|3|'&8n-y@ 11|ESWqg 11,hpIHX 11,jIwd0 12,m`y#] 13,tRzH5 14,$(`xIZ 15,$Mda@Z 16|$,%sI,&|$,1s^%8$T0F 11,$3`#ByitsE9N7_ 22",
  "72|4|}zF%l*S@ 18|-6JmvSm 18,6`QD:M8 18,JEP>og{ 18,LTA-u/# 19,Q9ekgo5 20,]8Qxeq( 21,zK3Q^0] 22|$,xr#M,$M7,&|$,$'0n7b)skv+Pe 18,%36S?=2YFXsG2(+9mPn 36,'PiXby<peNJrMmDb;qeP+Gs{' 55",
  "73|2|&ZpJlv|=CPg,W-([,&9][ 5,$`cA 7,sf4 9,OgZ 11,>:n 13|$,$|$,(Dg=rj",
  "73|3|$)pSFC5E~|-#(x4n.,66Q}h.S,I:ZGwPR,'r[$J(? 4,(A&[s<j 5,)A9W+Zc 6,+d)CjsL 7|$,;DB,&|$,B->qIEJ:MJ:,MiB<4KB-{E]@akT( 4",
  "73|4|S:+C*2.eR] 6|'}>3yoD?X 6,.+eXDDm0W 6,8h%#^u.]O 6,9vAT8/N>7 7,<J;x.PDUB 8,B>Z^L=lig 9,Qpir&?rQ8 10|$,0BzNH,/qc,&|$,*EF749Wty>E1e'$ 6,(+}i/o@v.V*3hsP:w@r4Mh; 12,cl2]u7dT;$k[[?_wRE-/kENjo:j4W~ 19",
  "74|2|&cNQoR|>'O;,$^$@ 5,o.G 7,J2x 9,856 11,/6B 13,)dH 15|$,$|$,(Qm?/~",
  "74|3|&+#1`cIW 5|={g.dx 5,XSz9jA 5,YfDq%l 6,]5(Nly 7,bDwDL' 8,mjV_*O 9,$.nR?h? 10|$,/oa,&|$,Oqb_3%.0R: 5,c=.u]r%3KOaoHE} 10",
  "74|4|&(uG}pR<C* 10|@{<4inpS 10,_eQee[[L 10,$C_eQA')= 10,$JBoW$+JT 11,$XnV9[ko- 12,${T%Thkty 13,%{X)G/a]n 14|$,3kvq*,7m,$|$,ZUeF<x?rQu/f%. 10,&6Jux-A:NOE]_f='J@af8 20,Qm?AnQkF*QzbU*$Ce;h93VZltG<7 31",
  "75|2|&k5BMv|>h?R,YvUv,&IGq 5,$hbk 7,woh 9,Qv9 11,?K} 13|$,$|$,(`(#{K",
  "75|3|$0{&M`$kp|-b'9(>B,7XL)8xD,L(FF@5o,(8n`(z) 4,(d;q]M9 5,)ha.n(T 6,-9Y-GY$ 7|$,$p;,&|$,%T.-ZShnc{g,S}b[Pmt>+fSwI3]B 4",
  "75|4|Vw;mF>`(-f 6|(KG:^Awk{ 6,/%n8)(d2x 6,:_oTR)pOO 6,;uWvd[+Q/ 7,>Y3Xv69TO 8,Dp~6'hro6 9,U@~dWLCy/ 10|$,e_#KD,xD,&|$,MdR;r7Lo->kF4>Q 6,N#PHBX2gSIk@@w/sny)v;; 12,u@[R(rd$T0GvarbFBcRj.KrSVzuN#$ 19",
  "76|2|.jS'h 5|qH* 5,JOB 7,7R{ 9,.'= 11,(?K 13,%xR 15,$h( 17|$,$|$,438Yv 5",
  "76|3|HTQN$ov 8|&Oas&# 8,*(;w*9 8,*7:v*1 9,*S}Oze 10,+7J*;s 11,-d=y&9 12,18vI60 13|$,$73,&|$,YNF&'Ui## 8,$.BJ7>=#:=l8q## 16",
  "76|4|6DtGT$_u% 14|${uE#)0; 14,'#P6}&k& 14,+803qsV' 14,+`{aD~2s 15,-^)yZ[fx 16,/snrfS2e 17,5j+T<Obl 18|$,'/q_0,K6,&|$,zdAIu:$9U`n_~ 14,%Wg4:ZCy5Y=0}}074cl) 28,&m&ffxiI7[0wpV]_Df1dKmpKr?4 43",
  "77|2|&zt9U(|@5N;,]lij,&YXG 5,$ptq 7,}'X 9,T/L 11,@`F 13|$,$|$,({)PE'",
  "77|3|$7AY_#^i;|.H$2br9,9&EJU7^,O#8~[jr,(ZV^$]X 4,).)Ct$Z 5,*6iSX#x 6,-kxplud 7|$,<[F,&|$,H1{rt]Cm5.[,Zy]Cu29[rh;+aHE< 4",
  "77|4|ZlV:$FB=WS 6|(x9I.{Lp@ 6,0%K`Os.k@ 6,<br=)vHx2 6,>%EvL9Axk 7,@u>_-SYbh 8,GUz}3_jPp 9,X}ajIb>2; 10|$,h]#Kd,$FR,$|$,S(]8)%HSy9PX]]Q 6,mb~*mEO2v#0c4i}19F>KB6 12,F(q?$[`SI0ML;[0>]pB]nS-_cKu*MX 19",
  "78|2|''r?~m|@wmg,$n+( 5,w6` 7,N;{ 9,:>[ 11,0?y 13,*@Z 15|$,$|$,).p<x6",
  "78|3|&OHz[]r] 5|A{YFUi 5,aY6*XC 5,bvfNDD 6,e[uC:r 7,k@^NHm 8,wli86J 9,$;2TedX 10|$,0Mc,&|$,XVUl-cK7sP 5,vaP4`#'?OK^g}=7 10",
  "78|4|&U)e-xEewD 10|FL68W4s# 10,jliXSv1i 10,$Z>C)NcVC 10,$bys0_uX} 11,$sN:S>a*_ 12,%?`X4oEdC 13,&J?+'<+s[ 14|$,bSiv,)@n,&|$,%j:*q2;ufjqV## 10,$G?k*~+RQJeU44{^8&du## 20,%PQ2GsM#npI%G[q'W_#uy`o6p;}## 31",
  "79|2|'0x0'C|A`~{,`ic7,&k59 5,$y?S 7,$%Da 9,VG: 11,Av& 13|$,$|$,)<kh)Y",
  "79|3|$=y^yk)0-|/2%}>X',:UJWh=#,R*K4SZ3,)#s'R$6 4,)SO55BE 5,*aUn_lx 6,.E0P%}z 7|$,=:H,&|$,KP]G~jca`x^,cfFJ:VKJqFf-t&(# 4",
  "79|4|_t[GuEdh'[ 6|)Ly*={gp' 6,1*nmN=.'l 6,>qX<vSC+J 6,@=6.zY2Py 7,CC/dYuo%8 8,JJ'LsSSOJ 9,]oEe[(}-Z 10|$,k`lG),0l],&|$,Xz}QD'^va7-.[7V 6,+i{1clk.zzokSq<nOd/@FI$ 12,$LF.bn`2?CQrT_-Q^~/W[R$Q`_Wr@In 19",
  "80|2|fTkc 9|(=f 9,%`% 11,$C3 13,bg 15,DS 17,5w 19,.[ 21|$,$|$,$.XNu 9",
  "80|3|^7]_Zz 14|(Wq:? 14,/=>+v 14,/ReAz 15,0$_zl 16,1'qoP 17,3@U'x 18,8])E~ 19|$,$Y7,&|$,$9y`5R[tt 14,%mGRwQcAAl%D4 28",
  "80|4|*EGwZ1qj 22|mKl%y9 22,$^he2j1 22,&F/k.>b 22,&UxhB^D 23,&x}vJp) 24,'nK$*)G 25,*-sQU4M 26|$,=-R$,+$,$|$,%Cx~%BPQwT`K 22,*bcC]+fqNMRqi26KG 44,*ZKE*ZpW(p^nGCh(N{ep&x) 67",
  "81|2|'AA$zk|C4s^,cmB8,&}7F 5,%&wm 7,$)k% 9,Xd] 11,C3x 13|$,$|$,)Y7j*+",
  "81|3|$DnZFH;g9|/y3y)P#,<0i$tJ),U?<ue%>,)Ij~l#< 4,){TK-o$ 5,+3*$@lY 6,.{7x-$3 7|$,(3b,&|$,+Z_gs`*sH##,lHYS@f~~6y^@np## 4",
  "81|4|d6*~>(-ZsQ 6|*$[s%1PVt 6,276}e^bSc 6,A2NL*yl(p 6,BaS{aj~Sw 7,Ey37/ohek 8,MLhwwv+Q; 9,as]{u;K*L 10|$,njG=K,$51,&|$,`MRHAV/NmcvJ$az 6,yKBA@u$]kjZkvp8ieQzM77 12,$o$h&CyXCiS32A{C+0;V*g`E1(s'J.U 19",
  "82|2|'I_*nb|CzX+,%$#P 5,$$e9 7,RWZ 9,<Q> 11,1N0 13,*z( 15|$,$|$,)hc@y5",
  "82|3|&v`=M}qf 5|FCo88k 5,jJLCA' 5,ksYu_a 6,nq9'ja 7,u*lPq^ 8,$'b2%BK 9,$HJgUYP 10|$,1+e,&|$,cPE4ntMPAP 5,$4oal}CX(M1`qh0> 10",
  "82|4|'+$d9~{ptu 10|L`+ioT=3 10,wCsO]S4P 10,$tvJ5O.7S 10,$~[wIr.HC 11,%6D<>.)pi 12,%bFsJrsk3 13,&xBjP3W6' 14|$,6odlK,)]l,&|$,}Tde):~E.~tIw: 10,${qQB'P7CJ*((VFTOxqh[Z 20,&{:iHDWwz%8~eB[=fcS1h5tZK43)y 31",
  "83|2|'R(u>E|Dg/=,fwbm,'3_o 5,%0hc 7,$/?] 9,[*Y 11,DN* 13|$,$|$,)wCVFS",
  "83|3|$Kzu{<8JS|0iR@7^B,=lQ;#{N,Xa&-qFk,)qAX+R0 4,*J=34t$ 5,+aD-pB} 6,/X8)&1i 7|$,>QL,&|$,RrpA_X]firn,v(Di1&@[&o}wqDI* 4",
  "83|4|hf[ag$Wq_Z 6|*ZH^2s>6t 6,3Howo9lBV 6,CZ%U/-RvX 6,E7sf{Fcm] 7,HbwI8xa20 8,P_]Oj>F?4 9,f0%dcWIeE 10|$,3FhIi,)A,$|$,1@axWTw/1?W]w2V 6,(nKaQz^Z`htQyeYp^/x<fx 12,i1b&ki[o(lvN*XO`y8fiG@SNyz{26G 19",
  "84|2|0nt2x 5|$';` 5,Ry( 7,;jh 9,06- 11,)Hj 13,&R. 15,%)= 17|$,$|$,7eO-N 5",
  "84|3|R-t.EvS 8|'X=x]= 8,-;waw} 8,-Ln54] 9,-pHlE7 10,._mFLQ 11,0JO%LX 12,4U?4le 13|$,)cr,&|$,':#k>mf`}P 8,$rp)CE~*-pV~yF5 16",
  "84|4|<DeLv.Jcg 14|%h+pj?2/ 14,(W?5WLRm 14,/JOP%OBy 14,0$)gTsZD 15,1:m$b@Ip 16,4-D%9/%4 17,;HW.L@^L 18|$,'v#r},&GG,&|$,$S7eY;?_byuq;v 14,H3H<~kyIhnG_[>JyNC[} 28,-Yu5#gMh0P-NTB6F7(CZx6e3D>P 43",
  "85|2|'d1j'-|FAet,j.h{,'ERX 5,%9l5 7,$3xP 9,^Q1 11,EkN 13|$,$|$,*;5.~v",
  "85|3|$SD{djy&p|1]/Cy*>,?Sll27p,]4}g](6,*?Tv^N1 4,*ufL}uq 5,-6K/Pk0 6,083kqX2 7|$,?0N,&|$,Vw22VGw3Zp(,$%i9B[T/82>68=z<3 4",
  "85|4|mPu-.`z>6: 6|+9IJT-ZBH 6,4azn;9A.4 6,F5g5$nvbM 6,GvgT+N[TV 7,KYvI<v?oj 8,T&6&W3<]W 9,jY.t0xH#; 10|$,u4{u7,1gV,&|$,oL-H0;xbdaTDENv 6,2Z`41O}fSH1X5a(k~pc+&FD 12,%r?oF$a9Y@X*bJ)/^-6r[Jw@XXOPW5V 19",
  "86|2|'lnoA1|G0k?,%6h] 5,$._. 7,W+q 9,>n8 11,2av 13,+Zh 15|$,$|$,*JEK2z",
  "86|3|'Eq](Opp 5|K1#xPm 5,t)o?@W 5,u`+ezb 6,xv2n>e 7,$$cN#5% 8,$4Lh@oW 9,$Va$nXL 10|$,%gC,&|$,2gzWEG:sJ} 5,$R^^sHBNkS.j&[vn 10",
  "86|4|'b(d3Ap0(H 10|S`E9:42( 10,$*Pe7^yiI 10,%7hp0l`(v 10,%A[.YI2hZ 11,%Vg:lE0lk 12,&-{M$]<PA 13,'O~8y~NvG 14|$,8Lm50,ih,$|$,$8Di0V3-;CXmQ{9 10,?<78LY@%.Fl#}.1s2Xvnl 20,%(Zkg<lbjhHnV]y@sI*#?*3=f.7/{ 31",
  "87|2|'uX^6}|GzbM,mFTc,'Wl^ 5,%C'> 7,$8`[ 9,`}= 11,G0. 13|$,$|$,*YfKv9",
  "87|3|$['8^CGI'|2S)AKq-,ABl1FOm,`qHidF+,*jN+aj_ 4,+GxF(>% 5,-hC*VN/ 6,0t.$YNi 7|$,?iP,&|$,[80vC$PxFtP,$2[:A>4n:;*xE~P0t 4",
  "87|4|rQXoZ:lTW` 6|+ujQxCmx. 6,6%o;Bc+$W 6,Hy/n9q{Gv 6,Ji^A9ZSDl 7,Na`0LUqM% 8,WY$=2~Y<D 9,o<P6&tW9? 10|$,xOz[[,2(T,&|$,x&8[J>hG+u2`@y= 6,56d{)i9VcyapCVHj?X_.TsB 12,&VM_8enVxExW*q>~(PDXWhh?rEf}PXH 19",
  "88|2|&Ne-S 7|=Wh 7,0rZ 9,)R& 11,&B: 13,$gq 15,z2 17,Um 19|$,$|$,(HBc' 7",
  "88|3|)JEH{kV 11|^}cKB 11,$@-lkB 11,$BHw;v 12,$G/Gt' 13,$P{Aj< 14,$g@+2T 15,%>_4CD 16|$,<&,&|$,%099F9:^3 11,&@oXVe}Z<1VW*2 22",
  "88|4|$fv_sha{f 18|5u$C=z_ 18,H8KNpD- 18,o7:<mcR 18,rp}%#_{ 19,z]eCMzh 20,$2C_V55f 21,$`@VVQ+0 22|$,;b7s,03,&|$,S/T2>QV);$A$ 18,`cS9][+W]Cub1=~hqp 36,@e=&9KEk)jKFT3kZB]FzMtLY9 55",
  "89|2|(-EPl#|I]$#,pf'#,'kQ# 5,%LQ# 7,$=Q# 9,cQ# 11,HQ# 13|$,$|$,*y}T/Q",
  "89|3|$d#-iEWG#|3MIOx$#,C8[mg+#,daY/je#,+<08KD# 4,+vw#zK# 5,.A.~?h# 6,1W(]=$# 7|$,@GR,&|$,`kesV11}+dh,$?dxH>vr$Q=Ed0^*s 4",
  "89|4|wiGJcmK)*# 6|-Z[E.e4D# 6,7Ld<>Wph# 6,Kpdgfq?'# 6,Mk+uQo`D# 7,QwdAiiys# 8,[B[f-60$# 9,t3g.u[q+# 10|$,{qg>&,$Y3,$|$,$&Ie<m(iZx[bh%]Q 6,%9mOBr;UPo97ZZFRh09%&ni 12,$N'[_lo^B*:C$}i^j9]N.*(Vvesc%PW 19",
  "90|2|(6GUP5|JNJF,%ICM 5,$8#> 7,[nd 9,A9I 11,3y< 13,->c 15|$,$|$,+/r[YP",
  "90|3|'s-P9u>x 5|PCbn/^ 5,$#VN6u+ 5,$%>AS@B 6,$(nkteC 7,$15eRlK 8,$A1WG&t 9,$fv;Upr 10|$,2Ci,&|$,{My=uOa3z% 5,$x-qrz=#y*d6j#RD 10",
  "90|4|(BU#}(;tKP 10|[R`%)=~# 10,$;DXL.XOT 10,%X+@^mC.7 10,%d4JhXx{> 11,%{s`1NMks 12,&WaaCoM8= 13,(-S?APva; 14|$,:0cRp,$&G,&|$,$RP<ZTSqmC[W'## 10,TAhf`wD.>)v<{LQW4y'## 20,-Op;ffMR?+J?}5BW.Am6Iw24cK6## 31",
  "91|2|(?QCl3|KAbQ,t1:s,(#[` 5,%V3@ 7,$BK^ 9,f*? 11,Iu0 13|$,$|$,+?xG^e",
  "91|3|$l9&-;MmW|4K:-YY8,E5J?<A',h_mjRIO,+jWI2.T 4,-LeI9g< 5,.vkr#{n 6,2=(SwC= 7|$,(ld,&|$,0wVl7~KY3g(,$N2CcUq)SUx8M3eNv 4",
  "91|4|~=$G76x08@ 6|.D)bnqqFE 6,8zq?6h?Tz 6,Nw%.vD1WJ 6,P{^uwbe%I 7,UCYX(Tb-^ 8,`=Yc[6[_P 9,y?LrwxsU1 10|$,$$>@uM,2bP,&|$,$1`h{ZpOYd[rla<m 6,;_3&eHopI-ip[iRhCyH`D)F 12,(K~8^7gkW_3lm;xB`c&~):XX:kV?tY9 19",
  "92|2|3'gOb 5|$:lf 5,]9N 7,@Lp 9,2VS 11,*[E 13,'1> 15,%Hh 17|$,$|$,;].hQ 5",
  "92|3|^3_+Q-G 8|(t;;Mi 8,/tJq9a 8,0.NVUc 9,0WI6#` 10,1Se@4= 11,3Z%w^; 12,8DLb#4 13|$,*At,&|$,(oV?2>P9@m 8,&$^qlG$^)SEgT{e 16",
  "92|4|Cart^+:=_ 14|&fYW^C<Y 14,*U{S@'~D 14,3NT7BiRh 14,46qiA`wj 15,5j9BOccj 16,9@jJ2^Ja 17,B8g`{t/c 18|$,(gz&o,/,$|$,%C.ZxfdvBrYC)t 14,%=eyN8K4~}D[N8[6644 28,*SS[H^vqt985'0fLxzDe<1vJ%KB 43",
  "93|2|(Q~67O|M)e},w^4A,(82] 5,%a'9 7,$GOT 9,hd5 11,K@R 13|$,$|$,+aY%Ms",
  "93|3|$thJ`I(R]|5L[J_`$,G9C/%QW,llC`Yp+,-?ni({[ 4,.$EaMZ@ 5,/SGdxO^ 6,3$0]Ua% 7|$,A_V,&|$,jiNo>-[F'}D,$_(-[+Qwb{l:.y6sk 4",
  "93|4|$((24;0-pkW 6|/1<Fj$t3p 6,:UT9&}-33 6,R2Xx^oDxR 6,TAonI5o?s 7,Xzt>{zYBb 8,dJR@_Gi&F 9,$#a:L$<$zp 10|$,6hT+4,3#N,&|$,:iDD*-+>aCWxgt} 6,?ZI70S=MGbP/'hUj<8t3u2* 12,)c%~08[H?{RSrIIMw&?g%nf0YTi)3s' 19",
  "94|2|([D:An|MzQA,%]j~ 5,$Aij 7,ai3 9,Chr 11,5;7 13,.#t 15|$,$|$,+r4s9m",
  "94|3|(HQFrz`{ 5|V#L3s+ 5,$/xPAFh 5,$1mItiW 6,$5^8Pzv 7,$=Z]]+E 8,$Nl]Q?K 9,$w4EjV2 10|$,2}k,&|$,$/g=0b++o>z 5,%JD3ZIVUo[mYTx4Y 10",
  "94|4|)(nr)-=;?c 10|e>mP/y__ 10,$M*6eMkM. 10,%~3JvjkBk 10,&/Xbv2kkS 11,&J'k:w+o# 12,'+lbW5@F& 13,(j;Z8-cOT 14|$,;tFlV,*Wf,&|$,$rW}tE+BGLokVKt 10,(4'Z#(ZatX:C0Eyp2-&`&U 20,2B&xi]b2{=+8:fu<w<3(LrAq>S>16 31",
  "95|2|(en''y|Nq/I,{6nC,(L.u 5,%k/i 7,$L]c 9,kF` 11,Li1 13|$,$|$,-'zIX}",
  "95|3|$~VfN9BD&|6QZf?:Y,IDRj'z7,q-OgdBE,-qwEGoX 4,.Xvr4J[ 5,02{VD^R 6,3iAn61^ 7|$,B=X,&|$,p5XWb^o@)B-,$pRCeY)ov((H6%is~ 4",
  "95|4|$/-U7<*T/i_ 6|/}CW^#7>C 6,<9&D]uluZ 6,UW}'>^J&8 6,Ws7{nrZXl 7,]i0e~5axb 8,hjzQp15~g 9,$)=fXf`D#P 10|$,$+CrzC,$cP,$|$,$H~]6*O&<dhYfBhP 6,&Vr@r>k7v:'@xkpD+qzu7wP 12,%f=;W)(3AB=NT?p@CdTz?z(kmg4i9WC 19",
  "96|2|:Vfq 11|$u: 11,z. 13,O' 15,:$ 17,/P 19,)9 21,&Z 23|$,$|$,GhfF 11",
  "96|3|/#C@;F 17|$1OqB 17,%@pue 17,%D[b} 18,%L@u3 19,%]Am: 20,&$l^5 21,&uTB8 22|$,&H,&|$,Rb7ZbP' 17,.2;B.A_ZP4u? 34",
  "96|4|jH9J0*g 26|+Bo)h+ 26,4sNoPt 26,FS@3u/ 26,H.J2T; 27,KOdJ4: 28,S+(=:o 29,g$5GR< 30|$,+[)H,O',&|$,*ft+D@d~4B5 26,OUV/dsOVVO8&nRGc 52,%h-MzqnJ9GSq+xNHdPdM.$ 79",
  "97|2|(x~s?U|P`sn,$#q3y,(aPN 5,%uIu 7,$Qt. 9,n.e 11,N9% 13|$,$|$,-K%X%%",
  "97|3|%+aDT0>2_|7Z>;gI7,KW+iG{Y,uWP{R;s,.JuCG[k 4,/5F'yZ` 5,0nTIVkQ 6,4T`~szU 7|$,BvZ,&|$,ux4)>/v`T>L,%(`pa0^F1.$^U:xz/ 4",
  "97|4|$5Jwr~ETeGB 6|0qLY*4`c0 6,>#[Id+xWN 6,Y4f0b(Hh0 6,[ZDRwd-a4 7,ahwxGSFI# 8,mCR$QkTG5 9,$01SmEmcbm 10|$,$/}pGm,%8j,&|$,$V69mH:V&jnml{mj 6,(ASA$sIZ9xK(s(2RbB9+[Ko 12,.#Y9$m7pk)gHCe5(-0CuIx5v{+[yq3( 19",
  "98|2|)'dvp&|QY%0,%r(7 5,$KzV 7,fv9 9,FFW 11,6[g 13,.gA 15|$,$|$,-]A6+u",
  "98|3|(}3mlIIv 5|]-p?P{ 5,$<8%w.e 5,$>:PHDB 6,$BFVsxh 7,$J}<rM? 8,$^Kxx}= 9,%.R;Qtg 10|$,3Zm,&|$,$?cdR-Xc4*L 5,&%`gI{nesY0XHox= 10",
  "98|4|)q;O27a62L 10|o(s~p/K} 10,$ajfM%pA[ 10,&K<Z[u7dZ 10,&Y.U}FRI% 11,&wSgq>S*x 12,'`]MOF`F/ 13,)QPQwoEbK 14|$,(0W6;,s*,$|$,L`W(DeS(lVcD.Y 10,j(q(sbUw^Kj+%s;;nJMfm 20,*.D9tY636eaT#l;mK]VXiE;Y}U`L` 31",
  "99|2|)2Rc}?|RS#5,$'W:.,(v>C 5,&$w^ 7,$W9k 9,puD 11,Of1 13|$,$|$,-nlQh$",
  "99|3|%6*gsQujC|8gf>46-,Mr6Z.rC,z7a=c}2,/%kl>:W 4,/ml@@Tx 5,1Q1>n<` 6,5C5(]<3 7|$,CT],&|$,{~;iIUP(9*4,%>]y2/WPH.l94GE=0 4",
  "99|4|$<(&PO1650A 6|1jd}eR{fi 6,?rWUp#yT6 6,]}Ii-;%yM 6,`SoOG5nlZ 7,ezon@AYLl 8,r0kDb_C-t 9,$6<=Ev%XFl 10|$,$3aZk=,3yH,&|$,$eT#BZB2bpPT:/OD 6,O806yPx@dEi}in(YfEA7Hj: 12,03+9]8Lj]TF-Q95';=3%/M%Pqq`u.F' 19",
  "100|2|5L-%$ 5|$O%= 5,gEX 7,EU9 9,50V 11,+x8 13,'o( 15,%jN 17|$,$|$,?t0V$ 5",
  "100|3|jp?;0rN 8|*I21?; 8,2zvcBO 8,38B[9> 9,3i+wjI 10,4s8Ipb 11,7;yvy@ 12,<c;wzx 13|$,*zv,&|$,*o>A0%lRqN 8,'bH]DMCp@CXh-R_ 16",
  "100|4|LO{H5M3jR 14|'zAg$9x# 14,.%C}uR9m 14,8P*Kz&X1 14,9H9g-SPb 15,;BQs;lX7 16,?a`^E%Y6 17,JFwQTY^~ 18|$,)_c1c,'%C,&|$,&P^*=5:3&km6## 14,$G}p1-vwf>:mldst?1%## 28,V/Ab;:]vQZx&}XwxY6bO/O&l8## 43",
  "101|2|)FGS)6|TINS,$+E%q,)1QS 5,&0]~ 7,$]ce 9,sfX 11,Q:R 13|$,$|$,.8=6jy",
  "101|3|%?l@Qj3&~|9x#)m_P,P9~l:z-,$$&=^yni,/^]n@]> 4,0M6ep]v 5,26n7GL' 6,63vvM:v 7|$,P(,&|$,$JqR9W2fOv],%UU[tFoaYn'fX'b[> 4",
  "101|4|$B{]F.CAwc8 6|2h=Q3Tg3. 6,Ao5CP~8aN 6,a{]?@@ZL' 6,d`7cn@f_: 7,jEM.b(`w( 8,w2Fv-&0&S 9,$<_[@~9;kj 10|$,$7K4.i,'/,$|$,$u)VMGgz}G<=*?s6 6,0`%Edod/x#F4}88C'{={C; 12,'v]k=*NF94EB&NL:Qh]I$9xB[+Hn`(A 19",
  "102|2|)PMV$o|UE{m,&-30 5,$VV_ 7,l;v 9,I.T 11,8&q 13,/Q$ 15|$,$|$,.J=Y2i",
  "102|3|)X7<s%$f 5|cbKQj* 5,$IM6:I1 5,$K^`_0W 6,$P+w<V8 7,$YAel?e 8,$n.Q{HN 9,%@ymk%& 10|$,49o,&|$,$QNTo2y>m@} 5,&gM#Tn%q6:)}fq}z 10",
  "102|4|*e8&<{}Pf- 10|yt1p3b&; 10,$wZfz%}<j 10,&xb.w:P1= 10,'.'Sm#EM) 11,'N[PQ=cv; 12,(>MiZ*=`] 13,*?U2JB6zM 14|$,?X25&,+6b,&|$,%iWTyIY(.<shX<: 10,-@fl^oQXi[o.o$h:}:WmTG 20,CE)Y64+-mj$J%Q6)lG/Dgsv'sDpvy 31",
  "103|2|)Z[BW:|VC?o,$09S3,)G1$ 5,&;Uy 7,$c;v 9,v[G 11,Rl0 13|$,$|$,.]Ma.n",
  "103|3|%InPLA(lK|;22rpn],RdYpqTO,$)%[#x3:,0=MRda> 4,1/^D+=* 5,2xY4V_d 6,7%tLH+5 7|$,Dla,&|$,$/.*mANO)/T',%oVS^PE.t6]TUey/z 4",
  "104|2|'aGE5 7|GbS 7,5x` 9,-(f 11,'[i 13,%H= 15,$>T 17,g3 19|$,$|$,*Sq+l 7",
  "104|3|-YX0H?a 11|$&#j*9 11,%*WM8Z 11,%.eqe7 12,%50{-j 13,%BKHR> 14,%_t7ru 15,&F5UeH 16|$,'0M,&|$,V+7G'hRyL 11,+&*3;$'#oUOL@y 22",
  "105|2|)p51PK|X@Q-,$44g(,)^5l 5,&FbQ 7,$hxD 9,yUk 11,TE# 13|$,$|$,/'Cuh^",
  "105|3|%T2ddVWtV|<J>yOhg,U<3;{y/,$/5y@AD2,0y@#d>w 4,1n0=Yrw 5,3bQ7Z:d 6,7v0WNyJ 7|$,EJc,&|$,$65y:S9~W]4t,&0m}?;RoDM?)V+^8. 4",
  "106|2|)zZ3r7|Y@DC,&C.h 5,$bY' 7,qo5 9,Kyi 11,9QU 13,0=y 15|$,$|$,/;)(KH",
  "106|3|*8f<yQvG 5|jhm+L9 5,$Wb0WZ5 5,$Z&(718 6,$_mFuga 7,$id'}&- 8,%#pDqy) 9,%TQx[.L 10|$,&EE,&|$,BocDkpan9y 5,'Y?^^qWzbO4K2j4K 10",
  "107|2|**-yoj|ZA(B,$86`R,)t`t 5,&R%a 7,$nd) 9,}Ti 11,U{. 13|$,$|$,/MyucH",
  "107|3|%_nG?ud28|=gNUxQ),WvoU_M_,$4UURmh',1]7ETIS 4,2SeWxmw 5,4MXAkX- 6,8mc4e#& 7|$,F(e,&|$,$=_U++P5uzZS,&NM{{JPg9<GPUJGEc 4",
  "108|2|8$yhv 5|$ew@ 5,rCG 7,K(x 9,7w6 11,.CB 13,(VH 15,&3K 17|$,$|$,DPTQ~ 5",
  "108|3|y8CM&`f 8|-4TtuW 8,6RPNUV 8,6nSx<D 9,7KV7Yn 10,8eH;q6 11,;L;<dm 12,AX]yrG 13|$,+Xx,&|$,.>q(eP)AYe 8,*(}(R6=*lvpA2SR 16",
  "109|2|*@EgY;|]D{T,$<??U,*1V= 5,&^WL 7,$tX& 9,$$XA 11,WXN 13|$,$|$,/u:`y.",
  "109|3|%jl{;gJK>|?-h{G-p,Z_g7yIc,$:+eX)cM,2B6fKyM 4,3<K@_QV 5,5;rTF~y 6,9gY40IJ 7|$,Fbg,&|$,$EP#z.PWA_Uu,&ob;*UogGXR0C:1}a 4",
  "110|2|*K0iF4|^H4h,&Yv) 5,$n&g 7,wZ* 9,Nt: 11,;%o 13,1-/ 15|$,$|$,0.`Xwn",
  "111|2|*U~Sit|_L9d,$@N`2,*Hr} 5,&jAo 7,$zV; 9,$'aN 11,Y9* 13|$,$|$,0B;6Oi",
  "112|2|$AswS 9|.B[ 9,(5U 11,%[R 13,$B# 15,bg 17,E. 19,6l 21|$,$|$,%4Baj 9",
  "113|2|*lz@D`|aVrp,$DefB,*aY} 5,&v>n 7,%%^g 9,$*n6 11,Zux 13|$,$|$,0j{QBD",
  "114|2|*x)AVf|b^L%,&rT* 5,$yug 7,~XW 9,Qw~ 11,<Yc 13,1xU 15|$,$|$,1$+5]$",
  "115|2|+(<+EX|ceqy,$I'R+,*yh= 5,''NI 7,%+oO 9,$/$R 11,]Z& 13|$,$|$,19FWOu"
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
