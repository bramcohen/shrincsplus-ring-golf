import Mathlib.Tactic.Eval
import Uniform2754PairedLowFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Batch Paired
private def b90 (s : String) : Nat :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38
    acc * 89 + d) 0

private def decB90List (s : String) : List Nat :=
  if s == "" then [] else (s.splitOn ",").map b90
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def startsAt (k q : ℕ) : List ℕ :=
  match k,q with
  | 1,5 => eval% decB90List ",$_imBw[r].,$`aiG6tFvG#,17ZZXj<A05t,QNa]t+_38}},$?Pjy@FyYxkD"
  | 2,5 => eval% decB90List ",$ttP=k3p.f,$g(:DVEMjyg,1GF`z:L#qp1,Q_E33772L=U,$?OiB8^=5~Zi"
  | 0,6 => eval% decB90List ",&yJ<_^*&go,'H?$??W67x0,E3B}?u5:Rcm,$=AkB1%BpfaB,&;[dCO^)JYX=,.b8vOuPDhsJ4"
  | 1,6 => eval% decB90List ",'d28TL[HYE,'^{pSNh/[vG,ElJ{:a}4+*i,$>*Tw@:|?:[C,&<TR4f8a}F5_,.c#}k?ZAK;j6"
  | 2,6 => eval% decB90List ",(O>${w8P)`,'u~kS*1IdY5,FSC#}$98v$v,$?+~bYx0LRxE,&=nN$;nepCh7,.d)&9owyQ+C<"
  | 0,7 => eval% decB90List ",.VfSicD~J*,/K[M`H1~*pw,p=h@PanY7Hx,%qU+s.rd:f@i,*5=e~Zt?KRm^,:f9cQh0=CVE?,liC'IWwYOd{8"
  | 1,7 => eval% decB90List ",0ZTcj;JCQq,012|[kNjI/=,r>@qZ^j~bLK,%tPiT'GKJ9GE,*:<L|`X_$|Q0,:qWvl^j>L:{G,m?m0~3N)Zw=b"
  | 2,7 => eval% decB90List ",2g)uNH>71@,0toG+g];YtO,tTdivO{YBwk,%x**#T<~W0ct,*@PULr#X4S+2,:|bxK47Grt6k,mj)nVbwtQ^/V"
  | 0,8 => eval% decB90List ",:(HK6F[[l6,;Hb+k~ck*]D,$h{oe`l/$j$2,(pf$Wob*71S/,3Wr#pqkr7F16,Qm1aw[MiQ/Vn,$^&4JM]#(jo]6,&:dJ@&3/ap;>u"
  | 1,8 => eval% decB90List ",>z*Pb]_4Q=,=3;;pXM|)3j,$n>*0l({4svh,(yEmKdd~a2iZ,3ihr{ooY+X6k,R>z'pU`>.;XZ,$`9~FNSwQ1evk,&@o]?WYkDoK}8"
  | 2,8 => eval% decB90List ",D0&JmrFBeA,?'#J=e1ULTg,$t3QQxW$~fNw,)'I}S}3[Zmpx,3}q)_m0w25Hh,RiO0'xU'jFYh,$b*KfTUw2id(j,&Eaz(~?2QT75b"
  | 0,9 => eval% decB90List ",P46]uv0/vb,QgI[%dgLP=S,&K[RIix7t:*9,09$=saobU'4h,@nLMt8}>mX[y,|mP{pZ[gir~@,&1zO{x?5An>>U,)5O]`EuQG(_TX,1^6wzZ[z*xBVv"
  | 1,9 => eval% decB90List ",Zuk}_Hycny,Uf;iCF;lDmj,&X.xOCa]mL+w,0N[fiG2P&QBh,ABL~%i*_P7F5,~2Va8_:*<P#^,&7Z{C8(dyW~a1,)DQb)m#p9R|Q/,2'obZ0jv%Nd#b"
  | 2,9 => eval% decB90List ",gKi60rms4r,Z$dD]#CitZh,&fp_F[CG(0=h,0h*%9t8U$JKk,AxgB?YNvccZ>,$#Jy`F)PAWjLw,&<H[/_3$})Npr,)PS+`<x&E(Sr9,2G7y@#<cm#_>0"
  | 0,10 => eval% decB90List ",y_>k5wf[b(,zSGSccLGXCm,)FuoJfO{*;td,9T#.CCX&ZW~K,W^5}1O[m#HJ%,$mEG=VqOdB|&&,(mnT.2e1:nQ_P,0C=M*k}f.znt/,<$44Iww_||KIZ,S*9@=wCIf.4Dl"
  | 1,10 => eval% decB90List ",$5dNgf<6&LB,$&vvPK<?Y<]w,)br+m8Otnv05,:)P<h2i4G'si,XrsE/kk=]^RO,$pZ2e%w<&f2)o,(zs}r&|@R0cU/,0eusRBm<vDd(),<z+'u3cHgHR6n,U3YKy0($UK(Q>"
  | 2,10 => eval% decB90List ",$Mg>GSG}CL%,$2#OfA`eK#B;,*$F2S2N%^E=$,:bXnn9e[FX)[,Z=#F[CCc9zh6,$s_W<($_lW|S:,)*%97Q9R@hUP@,1%&=X??r(e6Fl,=bKc%v24dvXk=,Vl8:G=EL[.P_y"
  | 0,11 => eval% decB90List ",$gqQy[zxLIz,$elO|yp[(n6@,0EO8cA0<OcL9,I(|j}k][a~#],~d4Sq=y.?8O&,&6x{{2LVdZH^#,/ANKqO_dT@..^,9(O;v&N>Ac){`,MU97YgZj:QlYV,v{8(7Tz]qCj|L,$gj`)YzYf`d]]r"
  | 1,11 => eval% decB90List ",%8uBh:`s|'_,$vL19X;%u/GN,0|y@xBTg}bjI,J6d#|;Fff7Gf,$%Fm'UxCr?L`j,&=w+3GWEpQyfe,/]@Is..cP9$<B,9mt>#HOo@zL3t,OCmH2m}Y^:$F<,z{.Mh?E{9dc`3,$orC9<0w`]YMvQ"
  | 2,11 => eval% decB90List ",%iA8ACTA=3$,%.Zz%YQrFOZC,1_St[1@~vPQB,KM(IA;/&~ab;,$(Id1Sm|$dFae,&DRBLj|xF]Np9,/tJe4a%P=BoaC,:IyzwR47YHhbz,Pk;M@+mu(.t`;,~+UV<fu^3|A[z,$v4gjYh<R{YMN@"
  | 0,12 => eval% decB90List ",&.'_b}dN]nH,%~EEC&2?r]I#,8Ui>uJ4a>^K>,c?weTZ5+f0SR,$cRy55y/`AkH7,(RA5@M;**:o{m,6lC?C;ed9ceH%,GS_67Ewe}sO9_,k_zK'dwoD(=AG,$Vxt?pYiGCisA`,%}K7&.QSGZH&=d,(HyP8SfM*i_M[5"
  | 1,12 => eval% decB90List ",'#PgK(xhKFa,&CtdRzT1jb=^,9f8oNIPhi?P?,eS+1lTDED_]2,$h|(VC%cd?DbM,(aMdt/%k?wY72,7Fz;nG:j^jY{b,Hy}KfXg&Y/Ym2,o%[Wj<QWm07`5,$_E6[:Laj@UXGI,&2HW18_x9wVg_M,(eokp<?{PxEo#K"
  | 2,12 => eval% decB90List ",($&/OfMjgfZ,&gPcCue]&8b@,;#[UVlxmt>yq,gzx#O@5MAL]e,$o.2arAL2cYch,(nrqM}'3Z&NTG,7uY=<$j9*|<:4,J.[s4uP5o*ef;,qfm'UO.C0t?xD,$e9LpUOOzjTH2w,&>3D{vc'yRQJ|c,({cGsT/fnz+CYH"
  | 0,13 => eval% decB90List ",(Da1~c;Mqi9,((HitvPS=ZfO,E_my?170$d<s,$1A(wY(pGDr+E,%l[pix.ojrapd,.92`80(AVd2:9,Bt_c'AEiq|/E/,`$p+kgH^s80}n,$A*{@;mRu+Kq|s,%][>npL|&u'Dpb,($GPXP[*`_T>[3,.*v(c}wZc/'3+),4^OuL2<A4A.`?'"
  | 1,13 => eval% decB90List ",)}]r^B3&x`f,(dlVdDF1ID/D,GmtQft&j{@Oh,$5M64x._%ug20,%w0CVOdoWMic9,.TH{7a}@=]|R&,C~i$B`A1kW0QB,b^n<|?s8z/gdI,$G:l2R;69Bz#eZ,%k)5+s5b8Q9WU8,(AJn.]f`OAl]W3,.`6?36?_4|6&P5,5]/NqCy_q2uy%z"
  | 2,13 => eval% decB90List ",+nT=92s;<pj,)J4|#wLj7^PT,J4V=q<|[e8ug,$9}lrIX5amhwo,&&y$d|9q_S2vg,.oA>__Vqbr8U2,D|?/sW6AG9P5A,dm6E0zO.3<zbd,$L6$o&2^|^OmTS,%ui?BNM1&I2)WW,(Vk+yc>n7`2NMB,/+n:LM9Pg}s0|Z,6H(e6d&YD5El0u"
  | 0,14 => eval% decB90List ",+~l#W5Fc>K[,+B{q5}HC?]w8,Z4iHFt](<}<q,$pMrpe%uv_]H},'R8]G.*BgO(|G,4+L<syx`[DX=O,V*X5rN[Y}U=fN,$)RoKZcCpm0=9G,%4/=rK(Kz7?(AG,'BlCj=h.Eyb(6%,+>k$ZBDK4Mc2x9,4%XMKFiv)wdV80,>rY`ou2JF$;j8.,OL)Cox[:zmPk)N"
  | 1,14 => eval% decB90List ",0q&pbP`$;HN,.O'lu:6J`sRV,_#[UvZU%6JIC,$wtxF_=[:b$@),'f_:@B){D`r3?,4`qQkkaG[_Lo9,X/.#wPc'8WUi9,$07qIr8c1AeIkh,%?(`SGc0oa*+2B,'Z]``x5=TZT2<P,+oU|'#/KrYw``b,5%CdJ&32kItO1R,@Z3HI]tF&z$}?f,R?vZ5Yo/dC;~MC"
  | 2,14 => eval% decB90List ",4)2d*_tCKez,/gDP(eJq8h]Q,c8BIFdPnG9Q(,%$$bylr`yVS17,'|LXKI2Gu?;d/,56ybJUB}v*^Rp,Yu`Bxcq`dM$*T,$4/+|3}n_c|aRG,%Gv|=3_2xqyz||,'n_Zk~h.]c%9q#,.;N?qa:r3ck)r@,5nZgG($WZRBwu/,A|Cr6kv@cLvs>q,TW8v%EbSUj8hXu"
  | 0,15 => eval% decB90List ",3iS}jdG?^u',2JqhHJ:yDcy6,zgOntZ0cSwYh,%v:5jFb4=9qe.,*0QcpUw.)v6U;,=6XTcy0<zebG$,u(H8?HZ.F1N=>,$gIKY(g`uir)DV,&S3c*?X>nHAAdM,*&z%r]ui[]]:A|,2PT$BkW$`3EsuW,=O<wj;xc1o|@(f,O0|g%oVn0pH&2L,k3hs+o/+:O53%J,$8s|'gLuX7m?>YH"
  | 1,15 => eval% decB90List ",8Z9A({J%<Sz,4Evo/a4Llq_N,$%BFL;cw+|u0(,&'2+4V7{>*{%/,*S1j2>{83<kuY,>7bmkH8dCVvg],x_qV+PgG]p7/o,$o^Wd(*LI9ZD}j,&g8rGWwtL?Ccog,*R@HPv3xQ%}9R~,3J@K:sbz6#7$|~,?6zKGe{Ud)_Va*,R1MDFt7EZy[vPs,p/[alu@Cu#1Cgk,$@avlp^/(E2@e40"
  | 2,15 => eval% decB90List ",>0SyqO8Qs)V,6U:Z*tGO7>M+,$.ZB(F<V[;7[S,&7=`4k7)RLVQ4,*{'_ZHY)o?i7j,?4z0Md9uMnk/%,{nvQ/&*5+gWpG,$vR*AP&Mv6)9B[,&vdK;h|$:8oV1o,*tOeK|SE~K|}hj,43@w%3}}IkJ$W_,@X2aZ$lo6}.c+7,TSs>luj_o}:]mV,t'Q2xX|z2e.;Jx,$FrP10L7Hb1)l=&"
  | 0,16 => eval% decB90List ",<dciKt]Zlhr,:65.@)+kRn=9,$PLu1{3eSy;gX,'QP1~|b/C4#&H,0)`C7)h&31$j:,K+twjxpFdo5/[,$I3Tb]&JTLO;M3,%i^^}/LC+kV[74,(]:`j^tc%xyz47,0>;2)UC%]'jVo&,:_?oI|I2Jd+v|a,L@e=afH9c<_Na},ievh`CR})'eX/},$;77G?{Bp[dJMC2,$|+3w4k*yliUxew,%}gM&^L*n6;/u#f"
  | 1,16 => eval% decB90List ",Dh+)ocAw*D',=L46H[S6&)i3,$[REpil58vb<*,'h?mp^c3A[p5r,0h[zuXTNrsI}O,LrBKJu?Wm4)<b,$ODk6pehNWV+>:,%wgiqwM};u/2]~,(}l#:vP>VWn_R=,1)geE2'uvlV+EI,<99*qnfQNdH_TC,O;60:Pe?^$L`k^,noss[K;>HOh:RH,$C]{>l<m=Rp=2Y:,%/D5}`R+x`xs0WE,&7mF/eAZ@o*&yz#"
  | 2,16 => eval% decB90List ",N#.n|E*M4NK,A*lHp60r8#g%,$hgq]zZc[Ag5#,($6E*zF@t&m2&,1R)$8pi.P8)+p,NU^h^9>V;85)E,$Tqrj^&`E?P@8{,&'XEaF'Q_0*j3b,)>CasdKX(6^yh^,1eTF2/;[Aa*Xvf,=Q.[O'/R?4&s8j,QZ([2zqo6m.rPg,rvn19D>`V4Ru]f,$JC`HYJq]rP}G^1,%9w]Wv'~$W2Q0(G,&GlVI'.:%2s$*5m"
  | 0,17 => eval% decB90List ",JE^W*gbXOVD,Es;U4PY[c2iz,%>Rhq|eAgp%a),)rxNec5_DqW;8,5y&xI>**T*M%I,a&v0{(#_bhJLH,%61]#;H1{ZC.82,'B7<^mjm0Ay;ys,+rD$4.<u0AIxPD,6po7n)~z+=JHKF,G>jeW4DqC(54#Y,dDSb=`VKDe;fwu,$7PZ6)|Q>9h@e?<,$}Z$7a0m3iymOI[,&00EIQVNKC%E[Ra,'h5Pp0zqe7b)*y4,)|WgswN~J@[u:0`"
  | 1,17 => eval% decB90List ",WLHK}~?J3KE,K4GUoIy'd~KS,%P_n&~)~qF+|T,*<w3y.&x?*TMZ,7)6aW+6ldUS}Y,d$lx0pHFlM#JG,%@Z)L@~cvHMPtK,'Yx?rg%jN0/R^`,.N{np:bq=.#dNO,83}{W(z?2b;1_|,Iysy$/*R=A58``,i=O5W0UWIIEZ~9,$@'O{Dmb0fJSFuS,%1dJ;)YhEIk|tEu,&FB/CT;N:;LIiou,(/k]p7e~rn;VCwy,*SgOH`<zTSogBUr"
  | 2,17 => eval% decB90List ",g[RAq)4NOXh,Q3V$^:ktoXw+,%ej+`[</uB3%5,*eF+pFPYlFxI^,8D9SzdLw.`ccn,fu9Nq52&m7IEd,%IwF:c{gn6q+CN,'nxaw:O0Z0(jPp,.|gm?Ef:{Gy&1g,9:]LO)2{JHQPNa,L)p];P`fTsUiRJ,m8qvsYuA38LF?<,$FvxbV%%<c_eWI$,%<~]85]|h`pC=fA,&X+]{.Z0NdQ.j4*,(JatsLScrN;fLGS,*|*ol&#(~~|x~Ew"
  | 0,18 => eval% decB90List ",_x?V'O4/)UV,W4HE+D~w<WBi,&Mzsb5utV$h@?,/A;p<ESxcrvD&,>SliY<Ph>5tK{,$$8:PDY7?tVmC),&F0PSUc/q/<8;c,)dGK+q*4^d~d+/,2lCdZu~7thp.Ph,@t)kqOFgZQVISg,Zd2iLIcte0}irO,$+k5d(UZN*FcX5V,$ucDcm3qfvJK?um,&/=f.J}?XuZ4.?/,'vo}]A~wFd#P5p/,*M8R1Kcr&nX_k'I,/z}Ob;1/euLoLlN,4`G@J}~{a~b(*p4"
  | 1,18 => eval% decB90List ",tm^M4t{7$i6,`as?oL5NmC9O,&l+.6=HwY{[1z,/|E(XZ['Mfj2V,@Ha.fO4aoU4Br,$)2)TyR]L?rmu$,&WKge8b:]u#a*4,*1Zyw.BGp(211C,3mXh9pYVDqD<.|,C)9VQ<]B_{{Bo(,`*#Y9{qvrfiM|8,$5v:vs*h'.Jn%%W,%'o3;0HzV1w2S5E,&FW844|3sLZ4k`&,(AO]+DC2}W/mYT%,+)bc>g~@GDm*<{B,0s2';RIGO+U14_W,5zhdRsu*q5cqbkA"
  | 2,18 => eval% decB90List ",$35ufz'lU6z.,jARmOi@wwO+.,'2S*z$D_ZT4?c,0c53HKznSl[R_,BS=g^WiD]AsJR,$/wm#HK)YKb?rT,&gxL(.HTf1o(@),*RoYtXCQ3h=Z_+,4^tK=jbI^1bA$[,DqrSP&YAoz5j$e,c]%Qi1'].#8|EG,$<LtLoC$TV[{[5e,%56?j[ub'_}oV>g,&Y>n]7v:NgJ?}@z,(_ybWOvQv`=Wy&:,+X<Unpl:Qwy]8g9,1ZGd<&Z'.B9>j1Q,6~PtvagRC3^;UQY"
  | 0,19 => eval% decB90List ",~Lo@8tmi8*>,qQg//yUwk?cH,(3YPh2fykJSmm,4?r;KSEQ+kKZ4,J~C'3;(UH?42D,$T/Yp?oZp'7f=T,(0%).J&b;~Tz{5,/;lVqypK@>NK1>,:9t=QSo|2RDf'S,P+MV((;.0S%SFA,y7OeL{/a'_/GkZ,$df@4J^fJ5/U5.c,%y}87>VPt$<w9g|,'pqG@XPH/P:7MF/,*]~A3WI8Hbd~2|d,0Y+Jl.ty%B1F;9w,6%}`[?g=g2BdSME,=Cf7PcuGc`)uA%O,FyZP~=CMR+swS)l"
  | 1,19 => eval% decB90List ",$E:N;k2}U(yn,~tmwH<wq<P>3,(bW@e1^ataf:K,5BwH)D+x/LLU},N%<'ju)bj39ea,$]0g|Ek}QeSnx<,(L5)1)7|>0H=?4,/|`*Bp%nSM'T';,;ts;MGU;wZ19rx,SaI9q1W~n7MU;v,$$Cc|Gu5)GK<MSZ,$q{QXc'}]1AMR=@,&7#o5oNvn$g5v}d,(<l[iaDAFZ9sPl9,+?eHK2y<(lUrqVh,1ZOK5xc|_WLb#}X,7S;DV2~>rQwi$l9,?MfJEs8S;5tlz9F,Is.P5b$7Z3k`>g%"
  | 2,19 => eval% decB90List ",$lj_|u8#:$6A,$42P=T$gtNm%a,);veUx{Qh>qgo,6O:<{$Xz~I%cS,QN?#Ifv3kuw7c,$dwVtVUaLE]J&],(fPH%K&@+_zNB$,0X|98t8iX^imvz,=;Hnz;7x{=[]6@,VXyDm}lhksY8}P,$*12Z$0E62k~k:u,$|au}F7>`u:Xj%.,&I].%kcBh/$Jk5z,([Kx:}?}={R1B>$,+pxCi/kVy/%sN3(,2JKp`*IpO2&B|VB,8f%)3}8yH:/a:@e,A3QgA{7u@oS{}tw,L9Lna[#.%f;uZh7"
  | 0,20 => eval% decB90List ",$Q8O9'S#de9o,$<3$GAKO[gf{i,*[C0LkEC8eKr=,;JE?~JF~wGc6N,]vX]%=G$GNoo;,%>*Ib3'Bn;#N?2,*dI|LUuCq`*IS^,4Td{ql=mBo(0D+,EF36[9)[d>{5V=,g|D7bDyb$iM1]q,$Kc5gvisSxag[u+,%]3j<vEQL)<IfWF,'S{TM_bk<sGebg2,*M(BTm*UR_pyF1<,0h?xr<ix%1jB[b),6pdR_^G'f;yTOf/,?9`{LE5'8k#ysmy,JQ+%><qXu|1r$<n,Y=IcbCGG?JznA:t,m>Q5pmZYKsZBj|d"
  | 1,20 => eval% decB90List ",%({irWAaF[#&,$Pv+khMmjgF+D,+IeQr~wfoIA@a,=%j;Sj6x[g8ao,bfb{UJL:Gud&l,%Jtr$V7Xg7TT5/,+7SyCORbWu]k98,5c<)tJG3N`Q_)f,H%SFyj@8]fN?3_,me{Zj1J]&%c^kC,$W4_P&p6f9bxl.b,%rOVNCLi4`ViN3$,'z&Vb`Cu2M_G/V.,+13>Py4X:21]|)c,1oNVB=?OfSa6<s/,8O:m=<#Kz+<ne{~,A]`JvlYC@v`.09P,Muq3^Zxt;GylGF_,^}xsycBsZq|e+gn,saw?YB;Fv=XH5lQ"
  | 2,20 => eval% decB90List ",%gvIZ/*s8Kw<,$ib(3O%?<va&;,.@d.>Agrg<viy,>m|u.u4ZTm&[J,h7s(6JMNJEaza,%WF'<l)+MQ~Of#,+a9^Gs0O&gtbp*,6aojU<F(96<Acq,J9gl}+dRa}~jEu,rK=c@Hbton+W.N,$aTj)ox7Cdxj/]S,&'lnOpwPL'fB#i=,(>0H@8aix;o@vQZ,+ce'ZmT4}b=*v1V,2dJs]C9#8o+iP.e,9m8ihK;o)*i~9a',CW@qlm0ND3#9bL6,P`>=tglkuL1J];~,bn)hT9$X2=F{/CR,xqrPxsy.4a^B9VH"
  | 0,21 => eval% decB90List ",%947i+*0LGAv,$q`0%0.Rx$SDV,0*uvM%BVf#b=+,EP@c{te^nt#7[,wJdJV^g9_#CKP,&E}^FHP+/H.%XD,0N>uw3u@'(?E=_,<A5)?Dk&ZTauMv,Uvh^/SKwP22}D<,$0*_7qA%.m4H't*,%56{af##)b=s_@n,&~1za*g0*KZ1`PA,)v@V>wc[0$sozn',0EFX'Ilnl6?ac$K,6w{kLc(X9'_kt|W,@9.7.n]2H+{MD~R,M&XD/U58Dq?hOxR,_:*PMVh)i#}872^,um<O=uN6@6YxGi+,$8oWov+_nZXvqbt8,$^S$}/8hqry#@)vO"
  | 1,21 => eval% decB90List ",&+`;QABscc;i,%7Ct<(p$sDte6,1A*kK`&}$[E#x,G{A+B0p?0Wp:5,~|M)N5/w(SEgl,&Z1%=VWekL1FW;,1<XQX&7HN]wv<6,>1no{'4taLs5M9,Z0E~+g)@Vab:}:,$99STYE[tX0znCy,%GPDJ/I??DW)*1R,'F)n.N~*3Lm^8ir,*WDBjZ.6Q0dSSIq,1MbT)KPgE`6&@v|,8_/>.W>x<UQg1`+,BovXw54~^&/A(JG,Pqno23TE8snh[)@,d`?n#&O=y?s8S#x,}@O.@?@cxQDVkMM,$B~{Qc&LYsa}hfr@,$l%Yf''0_&}><SI#"
  | 2,21 => eval% decB90List ",'0Y/$AJ#+}6*,%[pu]q4;@+Wk^,2ct:T=|dYc}mw,Jc`iWP)F8VoJ.,$+YUL;[9a]phGk,&nrjLc&WY~~G=g,1~2#}#^LN'4oRn,?e8izc*R:%8T^S,^_J.;+%&a{RGby,$@i;0x$PL~Xnh|H,%VLiwzFB{p@~Mh?,'bi`I1Cu1eMAjE:,+.Mr>ahG@9J}oh3,2CvxG@nCQ3LFRug,:&kc1Z0fTIp$f{S,DzXD&U^qcD|`|h@,SzyyF{^2kDIew:i,i(pDvI0}a/o70*h,$'JOjTw/}Lfs%WJ?,$K>57[*zf2jGrf:O,$w%|`'`05_<GO@5e"
  | 0,22 => eval% decB90List ",&=M|z^3k/c{N,%c007h#(C@~>O,4}zYcDzM$q?5a,SZ4WQ%PKpg8X:,$AQzXwDUuwO>@z,'y;*=w<ieh1Bp*,5woTEd)FM7$C)D,GdZ3xBLX1aF6AS,o=}qT3Z87i:FI4,$cZA~9f<(qV['Q@,&>y^BlXRS$%kbZL,)%P^JXz?:#Y?V]a,/Km$U3}+6AJf1?B,65{L@kQ1?Y6o+(t,@/Ygg=d;<h)N8Q4,N7W30Nf2H'zxRHA,b[P=Mt#:k>DK%s~,|_|jBH??VQ'mId},$DnanRmuTWb6L{:g,$qj(4PWJD~9S[FG),%OA(Ci`1X]coWotO,&;LOGr<wQ(6c.9CJ"
  | 1,22 => eval% decB90List ",'YFAB4kkCXq%,&8xRu4:tyNJ(?,6pjU(8S}s;aew,WC'~fB|ii*NU^,$M3=nJ@|=c8NAa,(>UDL_$_#;F+Z&,74+mIFb[4jT9Kr,JW[jmw=(4H4PZj,uwRbn5W>$Ot7Cl,$q~SR[^p+7ZI/D8,&[h1>zwN&'{?or>,)]{=F|=q6T0J]pU,0Or*J2p3^)fxV_&,7wC*h.j(vpvr9?O,Bp%0oV3g0J~y'A.,RA#'%Ofo;}MUNja,h]A`vK>xn1u`.nH,$)6:^2?X6*nVCn[7,$P`6sAxi&b@6GGn/,%%mV}V9(SQBxX:Fk,%e]2=%[(*Pg'`=q6,&W:X*uCY6zUmZ0<K"
  | 2,22 => eval% decB90List ",)2U_&8?LIN(~,&q7p>W`yEX`%v,8xk1{c(ySzlYQ,[P=?9tK^qTA$D,$ZS_KZ7MD3w/Mi,(^@%t<P*e%kwhb,8@<#1R9$e9a4o0,M&#`U^|X{)Xfjt,{NU@<Up+z?NQP3,$}tyT>'cZ;UMmz4,&tHkZTij[>ba9lg,*/iGKGUg|S~ol(b,1B}O(F4NS3H]T$e,9Ag6/*z+o:t/=i*,E'D)?/l*3vr*MQ`,Ua_enMreaH3Hw'z,mTJ*'*l*A7Y~aK%,$24]fan$OrscA5PE,$ZBG7]$@$vQ&yVse,%4w]|#C>p@uDU~8},%w&YX3(AZL6oY'hv,&n}'BzO:`Loa)J8]"
  | 0,23 => eval% decB90List ",'j9jaSNV<nJM,&rrVJ8YX6`cS:,;p%d71ynut/KO,h85nEtv%k?S*H,$u6Pet6jbx1(Ga,*4=/RPRPD0~h=&,=ki(]|W:~FF3:k,X<hcv@W+u]8|#C,$8}?KJrQ.F~6;V+,%Su|qX9WR%$;/$V,'xSYm>{q_?w)0<*,.&;)IS6%.+f$iCZ,4`T8c0@?1X.U[Fo,>mbbemj=afA/Y3H,MfA'_Wp=puFD%]9,cuLNDS$BPvv7K@N,$%'8'}Pk2DZZTTn*,$N4>a~mXlLQ$<4_S,%&Qswg^#^zPs12D0,%kTL4$eK=n<%7sB;,&e~.c:Y8w~&J1QRB,'tpm5X(V{lq|Bn4E,)A=.KnL@vF]08Q0b"
  | 1,23 => eval% decB90List ",)flsz;P4sdtB,'a.TTo%$e;@|R,>YmA'^EB;][.N,mmUC[?//1/Tr0,%*})LP=W4DS#qP,*e@/.Jlf.E%z|u,?eThR)*;=y4wwU,]eS`P<IM2Sas+6,$C@Tj?CpnZ4;_CG,%kCCW/7^6NG+Vj8,(KN+IG0uM4$K@nX,.|dEkXdk.U(/X<k,6>mtB6/bKQ1T0|4,AQ3V@)jMo1:&5?_,Q{A*1RfBh5FT}hp,j@/;M@sSsxdv@/Y,$0KM_he%KZuy=bRt,$[R]:IzxQ/8#./oZ,%:~:?M[WN%ZlX:5%,&(XvXgM::A=jyCB+,'+<M<P9S/aG^U9*Q,(F;y@zHO9$F@oqIH,)z%D@ylT`>j'1j+."
  | 2,23 => eval% decB90List ",.(|Q*;jWkzPE,(YqHm=yaVB?pM,Af1SecjUD3V?N,t$mLq1m[v3':p,%AMTf%]geP]LRe,+:eD_0*lu*QupN,AO>O<M5tB%)+9N,aV:M(i[J:%D_*3,$K}MP6IO&7e'W^f,%}zlFj%s%%UNv?^,(qS6R5N$%AIRbBH,/hBfvb?+'Ch_%ou,7^0YV$zmVX.{qn0,CdgM5Y?CjBp#<xO,UKb;:hJ4Y;qwK3@,oWDj#ruJ'S0DE;},$80l^p3Xist8gB[D,$gMy[{d&ZKJ3HI_%,%J3YZ'5CwsVc/_f_,&?1wg`6~ovQ1I8Xk,'HX_G#2V296(gF?t,(jvvky@2^;Mu]C8*,*Mnpz2OW&toWW`/R"
  | 0,24 => eval% decB90List ",)s^yrJ?s^/UE,(Q~;[^8T:jS0P,EA:jm>]l1</w),$'>Nzr$kfYT9(r,%c&@)dkjhjDtE8,/DMpnurjsH3}OZ,I(~'CuZ~+3c/wh,q9s.RUZFXvJ@dN,$m|U6a=[[Hd7VCr,&hSd`wctM85Yo*7,*ApkDw74[UJsx$7,2M*@=3b4Rg:)SCz,<AsBPHZoFq>oxBz,KMy$Iks=Cakq>9_,be=a0w$d$@|sdd2,$&>m[|a/d*jI>bVH,$SkI5$MuE8Xccm84,%51S0J)c=k`}Lc?},&&e3Lk?@Y%.|3Zk#,'26Qk94nE6#?kw8V,(Uaze:3>*6o0uc1X,*>VrP_lnq2TUHnw@,.JZq$~M)ayh`$OE%,1#rl8^k;rFXwb72]"
  | 1,24 => eval% decB90List ",.juZW[QVA@7V,)c&3<}uT&>.#4,IG_BFG4RJ4(tw,$1U%8^*54Y:s_[,%}t.32s~&^X88D,04JXWo_WXB_]$3,L$Z%Ldjo_%0py%,x)F;(iKQ<Y<6;;,$}vRuJBU=m{?%/j,'16hfV:at|Ed}Xc,+.B>vH$cV<DQDM>,3v5@DHh`.1l|wdk,>qaL+<yMpK)Kr#@,O]V^i&)8E%O;/@),i<kdO7`uI5G8%R',$28/~Nc}Dsgr`BtT,$c@?dbX4>nljQCxR,%IlOW9hVPi`i|6Bj,&EB7+HLuUej|iU#_,'X|mFu}QPuUY4WcQ,)05?(/:PmM&nb4N#,+&jq]V>Q6oX*q]*6,/GwsUXhZBnx}~os^,2:/dfREGy~KOE6m1"
  | 2,24 => eval% decB90List ",29p|HW9ty^@~,+(PiV]Hh:`{yL,N$Pe*1&Voe:UH,$:h_jgnu+A@JPu,&Bxx?~M|g1Fc;=,0}h)DvmKWh)8a1,Nf/IJAQiA$8G;a,}~`7Wv@A[=SY1r,%1BaPe`{:@M4%.d,'N(rn`9g?eu|IRf,+hr*cxt~Ou2u2rE,5+k'ns0fb}K1?U3,@y&%z3LZuFLx^bz,S'}(6Nc7ke#J9}X,naQ41hk2tk7|ZyF,$:Gj3@*_a?]u#?B=,$o=DF@ryB|+LkAGZ,%ZmagA#^[~JUG9cK,&]vpL@$ji?EwcfUb,'yxyivowV>teU6O#,)Z^n#cPlT.L$`Un^,+a5=@%V0uAl/E8/p,06+&(=v;`PEHPd#8,3;933&3|#8|b(dG?"
  | 0,25 => eval% decB90List ",.o5)B|Z>9GrW,*kI=&'$uAll7F,RF.Kjtz^u:mF%,$NG.]^EU{=Y;D|,&l]_ENEn<{i/>U,3s4..k+qve<*p2,Y6U}tM_h}H:YWM,$9ie/UT9@~sLG@v,%`?uOgp/kYC>FoY,(SMm4m2WYgZyPnK,/nZ6S?@'(@3}vD^,8u#fCb*laUV4GzX,GRc8wg|8]{&QU[{,^y=Yrg>H[mUG#Y$,$#v:JzB[zQR[Xzz#,$Tc=e_@C]^{1)&p;,%</wHe$B:b6WVuX/,&9YAZS^U>Wl_'slM,'R%D}9^k(i]JAKqK,)1xv}9fUX}YF@P8{,+8BTW0jk50r~L*+g,/ljSkjY+hkT8JfSP,2{=I{HEF];rWsB}.,6lB#MTf~=fX?u|_1,;Fn~6V.|zCk|_myV"
  | 1,25 => eval% decB90List ",3*=)`2M>s*TK,.Qh`V}h|J#34},XA#R/S/~nTL=L,$ZLSo/Y`F9&>zR,':iz4Dwi7CO$)+,5.#?X1)SIi=o+w,^aRk>~*P&*Y@B),$D5G~Go9Ms&a&bX,%xa{]@<'X3k.p{},)/YIh3d58ZHUw[H,1$3K:g=khx.MO2M,;/*)chOVy@N>hzt,KGa^]VQ5~/~Nw<t,eB0wrYbt)&%WA#p,$/{xX`='U7qa#V0c,$dx<ivp0t[r}Ut(1,%RJg4N<tnkd'/bh$,&Y>~zT{&j%+Lu>sM,'~{fNy}ljTdW&R6#,)nN^[%</=4/4Wel7,..Iutt?F3H289J26,0z{mk2=)D+^(Q58=,4Llvd#g6ge3LE1y{,8b)Y[QeaFmmN29%o,=gH=1VzMu>]R7VR9"
  | 2,25 => eval% decB90List ",82/DXQX`1QoT,0S0(Q7=*PZsdh,`+.T{BU*Ty:&x,$hz(4dOMFdi@f','jL$.o~JU&_`o),6BDt.~'JHNa^:y,bkHuk$f}(~Je<A,$M;27]Tq+l]>R4@,&3>{^9WDUbQV%Sj,)[}yNZlQsi3QBz;,2#f7&f3)h+u`[Ro,<{;]Gw+N`m6tO@A,NZ;5Y1L>?k@q)#f,j[hNT+AS~0gsl;Z,$8>euOzLfi|c;XOh,$qS`2Z['MBk90BFm,%es5*FcMIT;Er2i~,&tRfrFR>uMR^X]ms,(I@>48DSsUPOKiaI,*Ef>TB'S:D0#VujX,.pqirr]$:U%['L0V,1wEf=v5f*}Dfy9G$,5bP{F:$AIMy;zLl$,:9{?W0mC}C97*ti_,?bzH(|kj{A}kp8IG"
  | 0,26 => eval% decB90List ",2q1w|b`2.C6y,/sRQK&cs`WgF{,e&v_gh{[}`vdr,%%Kfq9U5[8wF8`,(5@+G_lv0Q377d,9Cr`#o(LRV0d<},nffqO;u;ZCE~`',$i'T(yzT?eEr..Q,&opN%On<#jTs<_&,+%s_42JOgChEf&^,4mmpvL0/rWWcyM;,B1j{yJ.z{v7yn_},W`J7Rk;S[m|=sv2,y_a%wKm/YA*=5t&,$P3HRVykR)Bo5'0(,%<$~Su1_Z*D)_~GR,&Ar_*grYT8&=~zU0,'i0T&_8uL25>Nv't,)^+upn.oA/#G1jMQ,.&r%rfP/9h_F6:+v,1+<=3t('f0>E^s2M,4tz/Wa.6vtL[oBZQ,9U:VS3IJ6.xD?`L),?52`c?+mjh`K^ar/,Ey>[>%]}kFoq(eaD,Mym8$Mrm$lb%+z^}"
  | 1,26 => eval% decB90List ",8q%m?*bLv~JN,2DPZ}oSfbtddY,m^$HYv|twPFu~,%8uwwhz|o$2kUa,(p>jPvll&_+B8L,;1Qn?F/TZ?EhfI,uB^~S?PqtaO5Ho,$xasG[|_^yh`9Ut,':`:'vky#V1J*Gl,+yLepg4IZ7pNmm>,6]fWLM#0tdt[Jq4,ET&FCz^C:R;5F7N,^VK=UweA<Pk{Oos,$'Fb:11&=:NVKrB[,$`P<BU=1B<:>Q~f_,%S9'VrKG{m'EM6)n,&do^|`^Gq~=5g@Fy,(?JI4uJ7*PUQHR_;,*G%@w~`u>K/gu'M:,/(UULk9=K@[baNsf,2Lg'l+_vM8#7q_pb,6`2233eP3)liFaCO,;n06>ls(=Xa}E=jH,B'dXpmI}2~/g|d^I,ISW'2o$M7.stqxWl,RE{NMNaK1&Ysm@Ct"
  | 2,26 => eval% decB90List ",@8$0WDwYUwj>,5=nuWz&uB?Rho,wMcY$pTJJ]+Vb,%LPfVLG*65sgnv,)Y_0A3)^LJ:WWA,<x:BQ|ij5gwYQW,{H^UB)I))_PYTI,%*<jl}yB_}pai7b,'Ys9Q>*K0@`Pdi*,.c||IY6.:hV09[R,81ghJ(RXoPcp(fP,HC^s&7H4&5@%hF3,cM_VFhY+'=BHHQ.,$1Mo1(g(#n3oy$o;,$m7V2hk;ypqLX`.],%gPE(lGyM1NT:/X6,'%%<ZRF^Tu{q$2a6,(hRgY?Mm]$>:TT^v,+#Z?g+?~N#cm{R0t,/vrt(F9s%HW[VHve,3Wl|7kU;`C'7tBc?,8/hlo9=*fv05dx~5,=ctRyh`>lifv2t)_,DL+_^ztuBl)(0R`r,LQ|o.xWYgNsoB{eT,V'c~=h'gze_UVv1E"
  | 0,27 => eval% decB90List ",8LKgO8%y#m_k,4/<Dz?M0`oW8+,}1h751z~IC$r.,%lI+[Of7.ED;g(,*4ufKfEj=]zLHp,AWhXP/@:O;tqcx,$39kOv]}@xK8j^|,%S#@37'V=Se3eDW,(U5tfyH[tz_in?w,0b<x3^O/]NY3sxJ,<&Uq@^y>lmLB2Tl,OU?ts[SJOlD02~',p$$SNF+^BYMQ&|*,$F=p*~i4`Vbn?{2{,%4<E9'a1#)(wB@s`,&@$o2EZrw14u`#Y8,'rlK?~zff%|%RHvd,){$.:#1r>LIbH^=T,.dAR53'ioFy))RH>,29TVI==)=>M.@NIW,6c]NN^](|]T$vVW.,<:`Rvut(1*[yVG?$,C'h[xX]u?%;PK=^G,K?|t$#4ul&y[#{=>,U5@=k_Hr9axG::L},auQ_6R;*6PpWg4zB,o_$~wMt*NbHRq/sb"
  | 1,27 => eval% decB90List ",A%Mc%Cy&Bu(8,7afQk||SOVUbU,$/L8Sh=#SQ;#I_,&)LrQhm[3(ciQ?,+0Q8Mi+.9^jK`6,D7BZOf8>yMBVoH,$=&Tt5ga_:I6&o[,%kHOL[)8@9qq:WB,)3Yi<:<0Ed_]e7H,2&l{QAoR03#|hz/,>l'Hq^8I$lb(^T:,T`P}MjX.pfgl7{@,xxVE~y=QLul87b{,$T~'X.v<OgwC7Zd&,%KKP/1LJ%9BbZCZu,&d.Gw7R]?~Vm}ftD,(L2j1Cf$<UUF07R9,*k&V2`dRWJrS8$)4,/pTBTn5G7iJ98V%*,3jc=.*C$M0Rhq=$},8gnPyAmwc$15g]:g,>wI%$af7elf4q1g3,FP)Lt`lnU8c`LJlr,O_NQ?KMx(0pE#1u8,Z[4b$G%R}$CFo:@L,hY^0R4uDP^ci^1{;,wn}y(yKgK]iKr.R1"
  | 2,27 => eval% decB90List ",K^8oe:mu_&]',;t/9Y1H`Hp'zR,$=WSt]*QYqV?FC,&G^PW^z:In}|k?,.:2G)+bP:?3`xN,FpBK{*AR%;xmyf,$F)</&6eV${qL19,&#nX<8P3X1'g7x/,)cegRHmn#5u;2Bd,36$:B9%Cp~hb;r&,A*ax(JW5?Mcyz29,XxVn`=<j{ns7d;(,$$EFrfI<[xLb0H?l,$b;Fw^JpZUTnki^3,%_h$]kQGO?{b@T[p,'%CS?sr2kd4Js>Yz,(w{A`7Y0r=(}lkR*,+MvJS}KsH|I03j+.,0kuhvOkKH0>5v8^t,5(%cUrm@[.$@k}2E,:Lfsz;#N}5dXDH/',A1bNcjjIyF]gn>zG,ICi*N|<Ax9UH16)#,S<wU2@r~ND$RYiF~,`1/^^Czal{hA~;c`,n56/i6LBJ>o@pSGe,~_f'}e'C_Y'cxRlY"
  | 0,28 => eval% decB90List ",@.T4Fh:7~p@0,9sWVK6(C3GvN],$C_K%m>RK}0x{j,&ngy~:z.K3/c%k,.tOpx4^$fKf.gP,LtX{{Py1tHO[w[,$^fv9%(/xl6HXzt,&Yogjd_MUk.xPCr,*|mFVdFUCXk)ini,5tZqsZXoGgbgTR@,FH?zH.6;;ZLncTI,ci9wgY@[RDOC]~T,$7SueMYXt('^?Y9b,$~h4{=2n3p4Y`/<(,&3$>8l8~RUnl{;3=,'m[1$cbT(H^+rGp~,*)R?}_t)]W_:&l/a,//LK.LB~Xl=z9+*),3.t;ywi4&j#CfH]W,8;#Jf)`.:_HaVRLP,>gb0)l`[Ncl*x@q5,FnCvCtF[?GN=|?&P,Pe}f[ZyOgK+yZMum,]e{XTP)D4#I<j[rT,l*xl9NHcv:LB6P]',}/d?H2F8I29I)ydM,$7/+*?xef87(vQ;=z,$NFkze7.]>6A06li{"
  | 1,28 => eval% decB90List ",L?8VMTv2TrbP,>x)>EQq%:f/][,$U/1r)=iu5s}9`,'8D4avEk6joO)A,0;u&%+a:eIv2Rc,PfSehDVCu]RQEK,$m4vvhhL#8>yhJ8,&}]#_E'?)a;=6Y8,+vY{L}]a'N0HsN+,7x_E@Zy1%hbh?08,JR|YwqDqf7H.>zW,kK?9v47X:md#'K[,$Dw+%m5yy8_ZT:$[,%:otKQBcZX'@4^J0,&Umo%jUP`$'Y+~ts,(H?NQtmF;Q5vJ9:X,*y_eZucy*E^zZ'&[,0D/yx4YEj}5$JJ@v,4nuOe`D72(DCh$fa,:W#WG54|Lq{9x[vu,AnB#>G%fq]Z}{S*3,JoLef*Sz.%giT+h@,UsYNBNPRhCN{]RQX,d:Ozmy9O[=fQ<{%_,t:8X{i$>NX:^+)O2,$+5/+xt|Rn9UN`;^n,$CHTDZPv|jj0KL9e:,$^9gKMa~'<VxL#M'="
  | 2,28 => eval% decB90List ",[JzfB9r@waIl,Dx(*tH=jC>aZX,$j;RB]H2.0DhLO,'aVydHSjzyI+`n,1s6Lje=`g.QEbo,TWc'J:Kx2<6)DG,$zS5H>CNq:o5L&H,'B([*wVt&y`WG|),.d:VhfGYqLx*FaK,9`?$U5eFtt:Va'.,M|{DDaCyvKR|QOo,qrgkIF['|_Z$_:@,$P/?]5N$88`T'3r^,%M@]FrY]/q_eA7_C,&sw5PAFucmWsFs]m,(uF&A~S0#2/9NFtH,+a4j(TtrLmJY#gv#,1FtIM=[Z1>%)3{t&,6;*Ovcoem'd9#OkR,<QH;Y_'^.9?{&1VN,DGEV`x|jA()YcB@Z,N5GCz:x>w1Bs8(AO,Z5X=j:Q4*HRkqh|v,id_Y8@]A6A.g_kNl,{(hU<+xea$[5sM16,$5[?gW4h#jb'o4igk,$McoO6o&^b>o|cdx8,$jbiR6W8><hijc3(b"
  | _,_ => []

theorem startsFit : ∀ (k : Fin 3) (i : Fin 28),
    PairedHigh.initial (Event.width k) (i.val+1) (startsAt k.val (i.val+1)) ≤
      direct k.val (i.val+1) * (Event.width k)^(i.val+1) := by decide +kernel

def Continuations := ∀ (k : Fin 3) (i : Fin 28), LowRow.Needs k (i.val+1) →
  Covers k (i.val+1) (startsAt k.val (i.val+1))
theorem certified (h : Continuations) : LowRow.Certified direct :=
  extend fun k i b => viaFirst (h k i b) (startsFit k i)
theorem directCost (h : Continuations) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2672 := directFits (certified h)

def Extras := ∀ (k : Fin 3) (i : Fin 28), target k.val (i.val+1) ≠ direct k.val (i.val+1) →
    LowRow.Upper k (i.val+1) (target k.val (i.val+1))
theorem targetCost (h : Continuations) (a : Extras) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2510 :=
  targetFits (replace (certified h) a)
#print axioms startsFit
#print axioms directCost
#print axioms targetCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
