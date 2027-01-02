import SearchDiffProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Alias29.SearchCost.T7

open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
private abbrev L := SearchDiffProposal2752.level 18447261662779191468
private abbrev F := full 200
private abbrev C (a b : Nat) (x y z : List Nat) (m : Nat) := lev 18447261662779191468 a b x y z = true ∧ m < (F z).length
def tips := List.replicate 13 S
def v1 : List Nat := eval% L 0 12 112 tips tips []
theorem lev1 : C 0 12 tips tips v1 112 := by decide +kernel
def v2 : List Nat := eval% L 4 112 115 (F v1) (F v1) (ShrinkCostDiff2752.readB89 80 "7%GMM;Y<pE)nd1Jg^=y?0Hj^PMRhA/m`yf:pgn+7SB1IpV9%}}MGbIq$bKrDx)d]_N~NO|<6O/~q*`*IS>RG]+Wxv67sy/+)yz`]wQ#g}M^*zmPPe:><l(s#kL{*mJy(WdxmbwiG{ULJLFb@/(b1x(<+teBb0IUs(wM`w`6#ASnZT>}l=Zo~wtZnt)vW)LRP<|HzcxwJ?kdiy6BbAGteElkqmo/1gX=n{w4<sU#Zcz%m{m0s5}o8%|r}a%FD#:):wGc={R;l}>xdS@uxEsF~}4K@SAw#Fb2~S1npJNiDW=kj`_AYZwF6*gL6x;x<pu>Vc)#*JFA)*t?VVh:^|46zMlP;Rp[fRK>NaH25]oqJKS^{4=A_F^[$/rO=1.cx`N?;iK17c67z(KM+jw6rTFyf8]#CNxEAK50Y0q0{(A`+0cAvNaO0pLH]4fUkw_D*e)[gLay40>1$Uqbrr*A>C91<ISEy>qT]8y<vR?%}<cpG<(?*QWs#1>fiSpej$se9nQrkh&>?r>;vVmG4C_;==){2R+BG@8P=&'@_Kx_&onc'c@h+@5z.;z*iE'w<Bc{N@")
theorem lev2 : C 4 112 (F v1) (F v1) v2 115 := by decide +kernel
def v3 : List Nat := eval% L 4 115 134 (F v2) (F v2) (ShrinkCostDiff2752.readB89 80 ";&(vL;~tJ%0&};HlN153uGBfS6yT<rdih>sRAFw;yXo;?Rdqck}dQJ[4~inuEw(b;3hHQvwVZ*_3VIjRFZYixx>~fPBBRb0{'wALeJ/[rpO})]I;2/XULi8^UtJA6w%zgz+P#Vvwf8VW@3M=8o:~*%KU%o.+X8r:djB$hVWD>'YVP$|WKR.aqqCaJ%bnML=EeTR7Fc9UyvV?j<1FKmRle_7`g+I8bT3>9+JeKV^'YGh}K@:sVaQ/|<FXXaTWhb.pq:>DZ&o{h?KA&*g6Z&zL7;n$J4c+Hx_40$y2XoHN$fmGgP81+vVcZ|^oyg%NwI^>+J>Z%Uj}.QpS#8_g<1H$Gi=glsRo'MeHT6)<>/t9.]IY;UP(+#m|u/KNNiQ<UHf[CeiGFE8SjK+l9%K]t8y~XvcxAlWoc=2/HE#]&/y{elv>d152(cKO;sZ?Ikcu_2Ya(X=wQ/uAJ~a<Y#i.WtY6^9A{b@0L^=<|hkU9GqmbxKYnyBdqT$=Sex_;J+(WV0n's#i8[*7[Knp)C;}j8wNek+=1nTA&vT)>Zj)J{Ubnn>5gAm/d_Ll%Ri=6.6oJql)Kb/+I1g$")
theorem lev3 : C 4 115 (F v2) (F v2) v3 134 := by decide +kernel
def v4 : List Nat := eval% L 4 134 274 (F v3) (F v3) (ShrinkCostDiff2752.readB89 80 "&`.g1gpyVU?g%bsC+^wwFc9$C%$yH$C>k|Sy6N'hu*o(2pQikVVpcO+=gE$znZ?alDy3U$mWwBHgSj5PuKNdI$@'3`>G*0EKuOg5<i'`Z@~H=6eY'9/t;bIRDgvxT~(tHCh(3'|<].hWAohndX^8TH3O72MJb&9GZbHojE4w[R]x;T(_ur2_d[bk`3yy.s|j9i9@Xg}#T%J9iD2|Qp6biXB=ltdlp|SAx}w.NdqBuIO|VqP+H{DN9LVQKW)>T`k9oL'C5t6u@TUZao.5>P;d@$4>0Fhgg@T$iN9:jZqBWA;5b+4L2kosu6zD@rZi>7)T%SZB%jGNt<&=##2<OE*^7fZyqM+;rU$lS*J~zQ9$t(#&8:NS83k8T6W&JgZrleJ_p06e@9u^V@*CBi4s<`vM'3#_/RV;LdPxy5M`ISs0t:91a$<%jvV/AgX'Ix3MjMWO&ai}&u4nE]`TUGoPY)g(^S}yp?QuQB4^ADNm`mtzf~Ss0p<I9P'5^?6^6<$)hC2+>RO'{r94/B2`8U'sg4A]Kx@C;tQ#SWX}b5[21Q6Olme$>~pfz`aVR^z~'yv=W=a2oP0(2Tcp=e3t%}Ft")
theorem lev4 : C 4 134 (F v3) (F v3) v4 274 := by decide +kernel
def v5 : List Nat := eval% L 6 274 472 (F v4) (F v4) []
theorem lev5 : C 6 274 (F v4) (F v4) v5 543 := by decide +kernel
def v6 : List Nat := eval% L 7 543 704 (F v5) (F v5) []
theorem lev6 : C 7 543 (F v5) (F v5) v6 1492 := by decide +kernel
def v7 : List Nat := eval% L 8 1492 1030 (F v6) (F v6) []
theorem lev7 : C 8 1492 (F v6) (F v6) v7 7183 := by decide +kernel
def v8 : List Nat := eval% L 0 12 115 tips tips []
theorem lev8 : C 0 12 tips tips v8 115 := by decide +kernel
def v9 : List Nat := eval% L 4 115 134 (F v2) (F v8) (ShrinkCostDiff2752.readB89 80 "+?Ii#[heH$_+~~}J3xl}^{rT;8;VlA8%P+Z.qRhu3C)sjl{]EQ:?$C^LjHO/0)j1mq`xR0I1YZvMqxl]nLt~~nfgixv4Td5R_+d_;)n'4/3^rr{AViV5Q9i{I3hn5`&WMt~vhup:8[tdV)_mJj$.7OdNwP'wf&TQC<1`:.&F6h&Xf4PTZ0PaVPz`<0Ymn5B@klw<o~z~PQUm3yS|YSNT?mrGKiE|s6Vaa4O)1]/N@&`EGrZ#{oK?BnQ%:QUB;5B#N3tn1=X3o/Y:(n)OY[(HCj[vU)GygQ..zS5dr.<E=0+*3:X'hQ*yrE_1xKJ$9STiS:Rd]e+ry=k2A2:P$<eU]j:>^/=UU=OJdZLJR<^ghxPZ]9]r#7u*OD`:}ZOj.vXlfM{q`;:%s)VyLbn(zQ~l4f3%'e_&'92t%H)o%iWIdN`e3WwjV)v5C2}X}A*|YA/w+&_^|UsO~tJ:H+wb~z5`giP79c$EN/>:z<<`e>iV{COVG`tO5C/{32l?uB2c#Y_@R{hltATq623WysbRaUSAHwj`xmFGopN{N?H9iE0STB9aKstIu}tBMg7gXmI&`=2s|U")
theorem lev9 : C 4 115 (F v2) (F v8) v9 134 := by decide +kernel
def v10 : List Nat := eval% L 4 134 274 (F v3) (F v9) (ShrinkCostDiff2752.readB89 80 "$28V]$JqTl@VjG::AZi1;^M[JzL23HWxlK7^#w5xZ'5t>|9fZSC6[xEX7$)9:O^MczHLS]CkW(#X85Rcq'D;94LzTCo[x}Nc2S&|7ab^wK0dcPc}l6lj]>wpYX_@RZ&kY1wO~<#AKQpCsvxu)N>d/9tFViR~uQg}nA|`8}mil2HGixn8|6`mI)>=_#hN%uhO`(SKAs|]&wF(le/t3YQD|l~l|Uv|}~JX#bZs]V1H+rby~N`SSQ+nN[o*kvVxm^454u4^y(VcSsm=mI(L@)&3=v8L%<5yVR0'uD9Grjh28k1Bk_l*GJ@EB`q+_~_a.pC+V)j^Xn65Za.{YJLEQ>L7_$a=e3E>c#3BE1e~.Po7dYFs?Ccr`3#;vDTE(X}/i|hcuhUt}swJp=]@44#I|UJo.DGxmAX8o|0ll77;K(q8SZ%QfhEq7T1{D+Z{TxP/kR`q5f]xS|0J/3|I%Ma:$}DRc^)t3y(NT#ZnJ8pH:l^O1`]lghfiX2ZKS?^R=REEK.P$^Mco41kn(@mN;8_o{SxFjGC1vJ9xVoB<y[o+/>Jip`Bi:9UMH}2MG{EQPFT9q'.zlV@qBO4xLghZr9P")
theorem lev10 : C 4 134 (F v3) (F v9) v10 274 := by decide +kernel
def v11 : List Nat := eval% L 6 274 472 (F v4) (F v10) []
theorem lev11 : C 6 274 (F v4) (F v10) v11 543 := by decide +kernel
def v12 : List Nat := eval% L 4 115 134 (F v8) (F v8) (ShrinkCostDiff2752.readB89 80 "75[|{'[52#obVd';0*;Y7}Z=%h42W/]x<_G1/9Q)R~tR`@M4*]yj3~[q[4SYVezOvh1qP*Tt7`DFs$.5eT1%*uF=W+dQ[o[rH/]]@LPk<]Ge%K`~l|5Uo>A9|N`Gu1I^@N$2$|f_{gFTMpfoh6dRXEK2:vKkVzS//W$%T^1(0VYeg?/Nw;}&m$EXzU_]@51o(Darg*Dws5z3~_'i`$;kwjR@G?|{c?uTeH]qxJ@*djxOtl/Y}KD8<$hF(J=[T0kZE981_=Okou`UwXlnf~93Q<G_;pzulki55ly2jn^1|c@[xtd=?Z{[C1&S)0UtT/w*4Jp5&/IYg9Y1.<JfcXdzPL5k)w[5_[a2<C;q0YSC}gfyi*gPxKp?bw=Vs}[WCKb+ERo6t5{6;k`of0t:kq3oY;K)<yoWME3iSAVg)Jby/ue^6rXd')5#{0*Q~W2(ncTa1fKQkjCOi$&<ao]_pHdd=u^:A?zO8h.JyR5<Z3/1e7>1Eo7JNz@R8D|^X4V6?y9>5o&lQerv^:0Jl0ok|O~wI=3OdAuSdF8oWO1h~QPal4i[<@M$N#EAhIC4D0`Zh")
theorem lev12 : C 4 115 (F v8) (F v8) v12 134 := by decide +kernel
def v13 : List Nat := eval% L 4 134 274 (F v12) (F v12) (ShrinkCostDiff2752.readB89 80 ":[}R?_vX3P^F(ufUh#dMJmB7W`9mDL=V8LGxVhSE$z[LYG+XUHk'FKP+&3M;eMp/:O'?NawOZElDISgj}Tu*Ou*CtTcQ8JF)V<ZyI:b[M%TRm{RJ7b/<]|Err1tcIu;iVJ}4'E`/W6s[~)ujqC8l(5l4yM[C|'[JWK2dZAJNK[&S3J^KkD^N@@$So6Dl91Ym?Zzb]m3lnbdGp9wR<;EOMT`C+3*[z>GqjAFh(F+kkrYdx<YJdgKH=f=^p^ZQ]9rF}W:p~+Wsf_q)1O*OhW{Gr?b^2l(&1I9Hxnzy:aX=a4tv~=aU1$KgB|wo/mAIppYj`aO$h*D;;e>_AW'6yZnZM]:X@?gLbK[U4~Gz:Siy9lRY)9d94c4YSyk*_%UgZwY}wnl~Hgwe)nz~vmbu3T/4pCSSd[[u*q7LgBeK/R9^C`H/zplYXia(cB$5#xt;c$6iZP.J7$KaaVTd[S;#u$Lrd5*w[n)}Y$zm4CCg%K3<q.3L860Ui~7vuD}0Afp<_GfreK])I{V[ewQ2Ks1LW$?0QU]&IY9zg24IWV|B_<sdDW+:H;QF$elDQ)fVG2wcDL^*G?L;v1Q")
theorem lev13 : C 4 134 (F v12) (F v12) v13 274 := by decide +kernel
def v14 : List Nat := eval% L 6 274 472 (F v13) (F v13) []
theorem lev14 : C 6 274 (F v13) (F v13) v14 543 := by decide +kernel
def v15 : List Nat := eval% L 7 543 704 (F v11) (F v14) []
theorem lev15 : C 7 543 (F v11) (F v14) v15 1492 := by decide +kernel
def v16 : List Nat := eval% L 7 543 704 (F v14) (F v14) []
theorem lev16 : C 7 543 (F v14) (F v14) v16 1492 := by decide +kernel
def v17 : List Nat := eval% L 8 1492 1030 (F v15) (F v16) []
theorem lev17 : C 8 1492 (F v15) (F v16) v17 7183 := by decide +kernel
theorem root : rt 18447261662779191468 19 7183 (F v7) (F v17) 26506828250875212235 = true := by decide +kernel
theorem fee : (26506828250875212235+1)*10^10 ≤ pwL 18447261662779191444 16 12921 * 10000000000 := by decide +kernel
#print axioms root
#print axioms fee
end Alias29.SearchCost.T7
