import PairedDigits2752
import Uniform2754PairedHighSlices
import Uniform2754PairedHighShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Budget
open _root_.Alias29.PairedDigits
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def price (k q : ℕ) : ℕ :=
  match k,q with
  | 0,29 => 226458681574569538716951030
  | 0,30 => 336406943403580220376461113
  | 0,31 => 498510307957906305057076135
  | 0,34 => 1612523908997026256163733961
  | 0,44 => 62239325524909609921104646194
  | 0,50 => 4801552304112540377078486347362807
  | 0,73 => 7107943354528510883894720457990740485
  | 1,29 => 37551172853173110637094998
  | 1,30 => 53919510060745972128182479
  | 1,31 => 76999358648325998630647046
  | 1,34 => 218540831397125727225126414
  | 1,44 => 5230648714152337078056979809
  | 1,50 => 1415000178209383259906051817327039
  | 1,73 => 2213938187156528419779743200493899892
  | 2,34 => 50538054690054357575907919
  | 2,44 => 1050200831750108653437412866
  | 2,50 => 495676865758237771086945340381644
  | 2,73 => 833222490665676444133240303474717489

  | _,_ => 0

def route (four : Bool) (k : Fin 3) (q : ℕ) :=
  if q > 50 then 73 else if q > 44 then 50 else if q > 34 then 44
  else if k = 2 then 34
  else if four then if q ≤ 29 then 29 else if q ≤ 31 then 31 else 34
  else if q ≤ 30 then 30 else 34

def loads (four : Bool) (k : Fin 3) :=
  if k = 2 then [34,44] else if four then [29,31,34,44] else [30,34,44]

theorem covers (four : Bool) (k : Fin 3) (q : ℕ) (h : q < edgeCut k) :
    q ≤ route four k q ∧
      (route four k q = 73 ∨ route four k q = 50 ∨ route four k q ∈ loads four k) := by
  unfold route loads
  have e : q ≤ 73 := by unfold edgeCut at h; split_ifs at h <;> omega
  split_ifs <;> constructor <;> first | omega | simp

def chargeAt (four : Bool) : RawRates := fun k q =>
    Load.unitCap k * (price k.val (route four k q) / (2:ℚ)^192)
def predicted (four : Bool) := scale * largeBill (during (chargeAt four)) * 10^6

theorem compare :
    85100242 / 10^6 ≤ predicted true ∧ predicted true ≤ 85100243 / 10^6 ∧
    108521733 / 10^6 ≤ predicted false ∧ predicted false ≤ 108521734 / 10^6 := by decide +kernel

def MediumChecks := ∀ k : Fin 3, widePrice (Event.width k) 50 ≤ price k.val 50 * (Event.width k)^50
def Local (four : Bool) := ∀ k q, q ∈ loads four k → HighRow.Upper k q (price k.val q)

theorem sufficient {four : Bool} (localRows : Local four) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ predicted four := by
  have h (k : Fin 3) (q : ℕ) (l : q < edgeCut k) :
      HighRow.Upper k (route four k q) (price k.val (route four k q)) := by
    rcases (covers four k q l).2 with a|a|a
    · rw [a,show price k.val 73 = common k.val by fin_cases k <;> decide +kernel]
      exact wideRow high k
    · rw [a]
      have hu : 1 < Event.width k := by
        have z := widthOK k
        rcases z with z|z|z <;> omega
      apply HighRow.byTape k 0
      rw [widePriceEq _ _ hu]
      exact mid k
    exact localRows k _ a
  have v : largeBill (during bothRate) ≤ largeBill (during (chargeAt four)) := by
    apply largeMonotone
    intro k q _ _
    unfold during
    split
    · rename_i u
      obtain ⟨Q,t,b⟩ := h k q u
      exact (tier k q (covers four k q u).1).trans ((Paired.limit k _ true Q t).trans
        (mul_le_mul_of_nonneg_left b (Load.capPos _)))
    exact le_rfl
  rw [scaleBill]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v
    (by decide +kernel : 0 ≤ scale)) (by positivity)

theorem four (localRows : Local true) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 86 :=
  (sufficient localRows mid high).trans (compare.2.1.trans (by decide +kernel))

theorem three (localRows : Local false) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 109 :=
  (sufficient localRows mid high).trans (compare.2.2.2.trans (by decide +kernel))

def startsAt (k q : ℕ) : List ℕ :=
  match k,q with
  | 0,29 => (eval% pairList "!0#jDbN:kh3UE*M1#X9l,K0lcAkgUW1+dxx.H3A3dtQ/P1?#WNg4z@;z_^~+1hk6oQyl#I]5F^j2$a0s[+O~qe>C1c|2*dKy?(enumM};t)23d2Tr;%IK3r=6p82D?5RanlKVIp(7p(2fxLeO^]OS,tcn}P3#F@@?8,!08%O*0x}3$Q@R03ri&/:<Vb~C3&?F&SDQf>na5<q6+3)()FV>,Y5fc*$+gB3.+NPDqAC$l,jFd'B33oM!LYr.fO_57N|<3;cuUXb7Dyb~#&=RJ3F9eMcXd0vT.NS@{r3T){p9_+NyK$afub%3gsafjq0%kW9LFj623~Ae&/?ZE,tQ~>}=@4#><RW&nl,&scLt3g'4#bTr0q(Y;#7,k3}<)4$0'AQ9?T$9|L0cSLl4$ci+g'u:Gg?]Hf[F)4%B^@xx^~CALRDKj,^4&,jf!l<Q6hWxiaB+p4'#6#.4w,nTJ&5V5ix4(&'IY,!#^BBHjT9bS")
  | 0,30 => (eval% pairList "!0$B|lbzX4/BUD>1$){}LyN2UbwM];1/_}7pS?fvChhS$1GI:bia7C?.G3Jn1}wd}oDsv]WI(iY2%UFkiH}]2?hbWLv2.e9M{bOu?$*ErF|29d}&e3vH}c&SV1g2PfCdn0y[FFwV=9x3##)+UvEv%<Bh:>483#xp+j[r<Qg,.Nckt3%Od+B]1}u:/3h%N{3(!rd8j)7kqV<^7q13+q^b#J=&2NXQp+i*32O)_j4~NHLMG3RWa3:N;]>$5ui,COo}(w3EMb}RMOE@>wYz,k;3T6=A+ptzN!=&qFhx3iSSXRt:#qIb9U$Qx4#%E9qDK<{##8ANNJ^4#EiEzzW]5@vMj^>F24#nkbjtoHt=r+/Akaa4$B^9&i,NT1eq#'g/)4$~Y~|rQ;eIsr&@m]Y4%j#/SC6sK#i;>se.d4&b9Ld?PQLu5/,F[&?4'hjcLv,4g_e0>U;@)4)!)hh:,ACdd!]L&1K4*Jf#.'BvyFsYoB9!s4,*9S7@;te&<22wO=R")
  | 0,31 => (eval% pairList "!0%,dQtU/c*w?S~1$f]=X53k^Gm:Ph13L.]in!3<A>9h01R2Lj{Z$[^1fh{#2#=Fq.L;a*03C[+n2&guqcMdwU9=_$.%22gU(aIaM>R:W9ia2Ao25VQ$YLwA^i0O2cZJK!kz]+t;3=|p3#FMgp!%]e9tVI~hR3$aD[Yeu!(el_]N4d3&q/gFz0{@rn_iH5<3*AZv,4#I[580UGV&30bXu1OU@uPZeDV{v38RU!Nc)qVZu~A|hi3C^7[^yGTaZ^IZh/^3Ry}OnJYiKjkBXU7,3iK}vt_I+{yb=yDfh4#'B6QR]bl%2d82teo4#Jw;ZU/)hi&nQf;;;4#xW'+NOf/!_:GgR]+4$Rt<F>X)lgdV&x'q{4%;MsdqALPA_kCTD]~4&2.9;3@UGf^1WM<kJ4'8bNjI*M#CMQrL0]q4(Q*Kh+oJ648ZOJFz_4*!Do1'+n.0ahJTcM24+gZ)aROA'[Lk{#Y+B4.gyNw$)SM]V<k'qh~41%R}tT>I!2gY{gVti43^Y2kzgS>@XOp?iW5")
  | 0,34 => (eval% pairList "!0))HAgaBW=e1JM1'{T?p77,&YKO~.1FA49td}pHk2DT$2#,@yt|X(ef^$p9#2$tRtaTW>7&)|ELc2.7?TZ9j,YB0e3y<2I*W<3r*V7h;@E6+2qT&!|}p8LdrqW?(3#i~JOC.aRz,>DjH23%XBu{%%|%PTq{O=>3(z&%|5REdG4,)}ye3/a9L/^LamWy5A06R38sz5[GEY%oDw3XWo3F|Bi^N375(|rcqdQ3[_u!_JFRQIKfp=,:3{!^({A>3LUvd{3Cp4#GEAFNxz[Q+IpGJQK4$!QiUCT<^P%7,dgdy4$lOinQo78$.}[,H|n4%mfiW3OiPnFq}VW444'){p+eAZ]*g;7c_}D4(b:Jos@?&sI0^P0?44*[|m*Z|:N;H]bthSK4,~g{8%j.R)7dtzD@f40oKZyyK|33J}>2'Hj4435jtj$*|m]~XYyu248,@/A69BNuMZ_7l%G4<c;MU$i<2;h'Zj)pF4A|_qE:|+SJj5aT:<n4H$6n9y1:i%}.sHD+;4NvfVh1.?D*bwJT@@!4Vc$3<X^o^hybfSI?E4aIzhZ1c=lJDs^+YQX4k5Aj2vx;}VyIZ!EQ}")
  | 0,44 => (eval% pairList "!0wzzyS|CI]^X|m1d~Xl#ByJ863zWt2&%&+j/RcU<k^Y>>2.3$5o6i',,YmI3y2@Bm<d!@dAWGl?l)3#Ig}6~%kN/FTT,eT3'd5uJwifFsdiwF.g30U9^vdWO}NJSbk1W3B_CIyLAmY>eTW<)M3itj[+VBp%GRIp$6A4#S:*'2,F(@jM*;zpZ4$ranmu?bQXRLb#anT4'![19$[<qR4;kLpe74*=eal#Qncr8uDM<~C40/1lF9xZ}e/*yZB?l47!)RI=;N*<utOD}^k4@KfEKNYi0;Q(i)!P#4M.UXzxP.%Csubsbpg4^h:1woK0q}aq|%5{u4u+T7Z7io6!oa]0NsF5#4)!^:adZ'wIZnUy*)5#UYgRj>D53*;r:OLsa5$#d|b%fF6^9kaqk[(35$VLYqC&*1E~G{F!0*:5%7~bmu6o}=HR:,MyE95&#Oo+Pp4p?{?t#XbC|5&y4YJO[2ML~msuc|6o5(!BzTKUXtH,5F}Ngh)5)8;LG51X;a~n3<nUUm5*^:hKbW]Sgz$xTTG}Q5,9_kcD7EN6</7[,dW05/'n7/5k4hZ{vWoa)xV51+&i=?F$RwogB'lPWu53DeO3o@?'5g;f*hD'@55v.?Ackr23|W/?o&KH58cWA.]S5jF<V@<%VGA5;jC>p#G0z0?k8Df:vU5?/d.aM;3[X6:b<1cbG5BnnA$3&#ibe4yuDz%x5Fnr_$/U)H]bj#eh^7_5K0{Z]cb70aK_wIzzEs5Op31A]45b!NK>/'S.h5TsR>Ba'lz~b+%UG5/J5Z;zsUv/m1?L{$?jvN5")
  | 1,29 => (eval% pairList "!0$w.1p^=hE|Bc+1$*|Q.r[gGadkYb1._78F7errz(@x(1C?@rX#|(Pm.m]Z1tB@@5V~7/;>jOT2$|LUCP2mPI@b?4I2+[pYjxTXKEdqr._25RmM8H|#a!'$8<82H0BXLI@ZWezLs@v2nmJWqD;KPsp2Pfr3#U[}>Heq9)XG3&[T3$o<hAD^Rq_FV$/,'3&qX8~pZhXDC&Z@s=3)z(ZPPRhd;li<7/n3/ND)+S^K'cEztTuu35vRFWq#6VPo^0Xrd3>g6@b6a_5Hb1GQ*'3JUl9E*%1T<A7+O,:3Z'==0Wn$Msuz9!:A3o{>b46}Hy5xboMbx4#,(jt|nyZ35VRP;c[4#L<cJ(f!w&P1bDspB4#tRh1!W5R2K0[UGF84$FmtpCDY;>B*7nc:44%#2r&vXh}jNbEl[CF4%gf_+AUv6Xk*#^;B[4&XY~qw(5TAv,Y<tZ]4'W~e?x=A!jP&1g'DJ4(g*1dx<rCH6z$[_eP")
  | 1,30 => (eval% pairList "!0%vC4~}X$E_!!Q1$jV/HIb3km{TdP12<[I/3Bs_l&;YX1M4f?;J~r3I.kq62#1geIr<Nu7=ZgO.2%},i8nBo(&h)>Xw20!XNlcaE@GDfY.j2<=;%MKt:ORr~q|G2V3G6kSC>*@X}Mqy3#/Ac3(cy4[vbrt!_3$2j}v}83:lBV5C&W3%ypZw[/p'y6Z@Ez33(k.V6j3.$j)QR?dV3.,7%?0C@gIF/Vgrv34M:d:~P~:@N7e<Sc3=ME!bfo[4VAyRWcf3IpzC6Nf^4cJ!:Su(3ZHfR'J=$QtlX[@yc3r.mlvT8#L_9*MPNc4#2#Kiv}z?nn2bYc;{4#U5lZv[%x7DT+6!vE4$%yJ5fQ>JdD/+/q0;4$]Qww;#W5o9DdPTOz4%CC0a8<^SFsb9?uhZ4&6wd;8wf]+KTv7iER4'8h*84kyg;mWWOLmB4(JI~EfD6(m_~_Z60t4)o[I8SBYb36|PhJW~4+J!v>ud.EdYk}O__*4.;=X;rY/N<7gG1+9#")
  | 1,31 => (eval% pairList "!0'67=nj+nRs8O61%^8Q,ID#ZY+ZfX16{A'9aLx)3Px.[1Yt^(f$E6ojLt{x2#R{a47n:I&fI:c=2'?oSN^Z.&S;ho$L24S@?CW#Sp@!Mg9c2EKdPNt$HZ5u[Oi_2kB8I&9'404jyB^W3#VP^;{$[Y,+/Zq~13%#c2?0/wiC[cS,g<3'NPu:k_#{1)=$U.,3+Jd'a6Yu*x5q/Y!/32O/I=^|nbK{h3V/v3;C]t>.7H3:%lfSKa3GxV]>h]KX}C]^f1B3Y54_HJT.;{nsWn<$3rApp,h~u'4*d2R;|4#4^r],jh1iO=hnbwQ4#[WEMXOwr;_PsCVNr4$2du,.~/qk&6L<o3!4$qh^cK'?e2Vi!1hy'4%bT!&7~L$/S(:0mYz4&c%N~9yIt2LZ7H=4G4'u<zBES%%QgkbTPBE4)?JLC5$(j5fwb:Mx[4*}e:/sw1(zg6rvv164,xGWlKVwVyR~t)#h|401rRSKod1q{n/iW}442fLmEbHCeYXPBp+]C45][WP!wX5_#K{[20m")
  | 1,34 => (eval% pairList "!0/7F;(xlhNiQeI1*,q|yb;LIt)Io,1NP$[D;er9z^9sR2#?9NS.?e63s!zqq2%NH2Z7TUr=61OXy2/e0Ua=X:FMW[,>W2Mr;wqcsa>GN:u^s2{K7_+7<Zs,^gEVR3$!SFi,4v|%W9_8093&*Ufw%P}*l4>tMLS3)xxPXy&Kw%]{s!_H31N_:%vY&a'WSpV(I3<#iS|@p!{:f{$;MQ3L.vWT@R^7:mSo,SX3ejTkOY;su]P!}gwp4#*:O|vfJILo8U]t.24#Y=p|/2JTx(u'<8dN4$<|DOCbLp3SN9e8_p4%3hFr>T!^~r9JAnVg4&AN*F{G(<#^c)DAl|4'lDAPSs!b}A3@O3j34)X}1Jwq96kt3@Pt_t4+n3kHzlbB,QwIhXsu4/O2CQu)X2?n30^E{Z42cEK*I>vi!?7e(pCt46NQ63?80eTCRInVMp4:xLSB/VrPkffyy/1T4@*=x+R]?V;>:DY1O;4F&8Cwt9p3V@O7MZBQ4LrX1FkkSvPv<U]l6,4TYge)R)(=q35fB:;24^C+Dw*uy2R*yV5qiR4i3*C&!vqi<6QR$)>N4t0)bSU1kF^{yX>}EF")
  | 1,44 => (eval% pairList "!1#[!<.Z[wZ{nQXG2##vi>*Lh[]Tj)Ee2'4_~R@(BzLU#ooI20eW<M3XC0kqmYBV2Ha3^GEsD4:;dvnk3#bWV>e$Ls5!=!Bde3(aFB1y3w25uymupY32xbXhW,X=Bc]=K~h3HB7UBM&,c@F0TBka3vIp>xl^H;5$diJrY4#nUE?>@CERurgef2|4%Epc[3ot}]G]V@;EH4'wuuK|&3?@Vq,98o#4+mPK>?;_.mu>jo{ei42Q(wb&3m[a(CJS![%4:Y$q+CT;b=_p_uMH{4Ee~htinB=Ch0&$Nf94TZtYG.QHv|0@vPz]s4j.o;ZG8q~2zjTzbB^5#&2}t:H1hy'aI1hIb*5#Fj;vTndbzgg>pB:]q5#o~y1G|*k0.%0d9#ud5$D%&eL]g54UL/1egV85%#+~zUmH=Ix[wLubI_5%kRloCqSPQ,5:_/u7P5&c^JSI=ywCIN</r=Vl5'is1Xg*stCMisQ23lA5)![dDZ}L)lp<:r}_O?5*JGS'BFbkKBW_@@=1g5,(c(y;d<s..nn_bP0I5.x}yigWF9&e%ZiEQ(D51$n1#l2sNXp_x_RgzB53EaH^lHHgpe'39=(I{56#'Dw{7[]e8i+{HWg(58xKxnw2&tFouK6yc]z5<0>VRnPDw|:@j:]5Y|5?c$i8/kk>#ChbL4@tS5CV!@Y9<!tDlby]%su15GlT|25s!p:H$hZ0y1%5LE{dj/lZu^6]NVd{I)5QCKN0F9N(w5#EMq]eY5Vf2doVt>S[sG4(!d't5]O7|6IaTohkBW(Qr:J5da^_|mTl|A,g?c]7mB")
  | 2,34 => (eval% pairList "!052&%rPU?Ohk4{1,Y*}!?ba'9^}bS1W5Myx$o1/Vn*/72#Q@34yPna5+H;kq2&/*Mx=K/B4EFB:v2127Y;n93.4#WBQT2R<OV{4tpP8|}K}b3#'94R4jwGf$ku&[q3$66kXLoZT&1z+i><3&R?f:GWKV/1FCAps3*jf?D9r]4wRw*[e133$as+Zt.Umy9@6:(3>c*M|Pzz;=ypnlQ&3PQN>=&TBohWjLkS)3l_3e^8g!17_0x7y04#5a$+QH~i!yWGc*MP4#jQ9/kga,~p<7E/b/4$RWt%Gz!'W9Iy9NYw4%QcKLG.Q>*7GWb0gv4&l&1m2@kH?'i)_DX&4(F9U0#eeJ;PY)UqOR4*E<bdC}fd/>+t%BfI4,nMwoH'^S~0_Ds)%%40iMEeAK+4I.nNJYT944<5,&Gb=UEEP1kkl048JqzVXy=IqQ*2dVQ84=?p?QeYoVh;/[_KAq4B}flOh_&@71mM_qL$4IQ:a5.0|iq)=fWBj04P}:HyOrIyBgL;7m{_4YLZ7_~gbgURqaTU=p4e%8PqsQBJD;zO&w$~4ok%S/Tve<B}oE;1Ou4{is1F,PYY}~+m[?~7")
  | 2,44 => (eval% pairList "!1$SR6#^w?5(%XR12#FjsvTy:'aJR~yZ2(P'V;VTA)w5tjSA23H=}+S>UjI2M^mY2R51>?)h(}9@t0|i3#y[P]D]k7f3Dnlf]3)Wqc@E)Uq7N$)Q<&35)>P^9w=CFPzN_[b3MH3%QOpJRUa78+@|4#$R,+}XL2pMl}C[pw4$'r[Up>I,FYp&HO@94%qC2;'7Y7SVHH^M<m4(f;}^i$tdCmZ/ZG^:4..xtZ8ewLf6zW>AjF44Y5ke&>U~p1(I{EtE4=izU}}2g1?=Lp0tl04JC29wn[jkq[:G<.7n4[6*}@g5XG56l]LTq~4s;+JtjS%Z/Yn+y}5Y5#3UJpFT7oEYVdOX}NL5#W6vGcfo.nP*+Ub5h?5$(MAoNet8RTFh$kixT5$aZ*fgdAfVBd<5%nEl5%G$AcI&|31JZ/mSdZp5&;1B~:LLUg3dJcrb&45'=QhFN/wq%3|;V;Lvk5(O_]7WRy)mpf>PgIHq5)u3ks?n=yYbuAHgVvG5+Oeif|ZeV4tW^a>OVl5.@w%iT66In[g*U+O)n50HI0@CA=a0s4]SeSDD52iwmAEg0$yASGwN[fP55G'*>Hl^UkG}XzOHo858AM^|!n6QTub]5?m&>5;Xkx&5:D@:,Mp0TqXb5?4WEWSjruVRZ}?19WC5C0Fv7NB;,/,V<w#/ZZ5GMg(l[b~P%_96oEYI&5L4$^@n>v@BYXT^S?a'5Q>_|o+w7{MpPR)yXVC5Vp{SdTju<7LboQ@G[B5]n1R3CeVy:R9(c@|#_5e7JIE'i~YcUuPy.(tT5l*th=xi.R(N(|S.!<u")
  | _,_ => []

theorem startsFit (four : Bool) (k : Fin 3) (q : ℕ) (h : q ∈ loads four k) :
    initial (Event.width k) q (startsAt k.val q) ≤ price k.val q * (Event.width k)^q := by
  have fit : (loads four k).all (fun j => decide
      (initial (Event.width k) j (startsAt k.val j) ≤ price k.val j * (Event.width k)^j)) = true := by
    cases four <;> fin_cases k <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp fit q h)

def Continuations (four : Bool) := ∀ k q, q ∈ loads four k →
  CommonCover k q (if q < 44 then 8 else 10) (startsAt k.val q)

theorem localRows {four : Bool} (h : Continuations four) : Local four :=
  fun k q l => byCommon (by split <;> decide) (h k q l) (startsFit four k q l)

def SliceChecks (four : Bool) := ∀ k q, q ∈ loads four k →
  ∃ B, CommonSlices (Event.width k) q (if q < 44 then 8 else 10) B ∧
    ∀ n, n ≤ q → ∀ f, f ≤ 1 →
      Tape.charge registered (Event.width k) 0 (B 1) false false f n 0 0 0 0 ≤ (startsAt k.val q).getD n 0

theorem checkedRows {four : Bool} (h : SliceChecks four) : Local four := by
  intro k q l
  obtain ⟨B,hs,he⟩ := h k q l
  exact bySlices (by split <;> decide) hs he (startsFit four k q l)

theorem mediumEquiv (h : Menu.MediumChecks) : MediumChecks := by
  intro k
  rw [show price k.val 50 = Menu.price k.val 50 by fin_cases k <;> decide +kernel]
  exact h k

#print axioms checkedRows
#print axioms localRows
#print axioms four
#print axioms three
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Budget
