import PairedDigits2752
import Uniform2754PairedHighCommon
import Uniform2754PairedHighShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Menu
open _root_.Alias29.PairedDigits
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def price (k q : ℕ) : ℕ :=
  match k,q with
  | 0,29 => 224301715105632514895231855
  | 0,30 => 331829849897507407284811658
  | 0,31 => 489001421446967157969412568
  | 0,34 => 1532488114450138351917801236
  | 0,44 => 62239325524909609921104646194
  | 0,50 => 4801552304112540377078486347362807
  | 0,73 => 7107943354528510883894720457990740485
  | 1,29 => 37421222574099573550327307
  | 1,30 => 53646882511938992293919778
  | 1,31 => 76437930551159269575616840
  | 1,34 => 213903714433787422704132400
  | 1,44 => 5230648714152337078056979809
  | 1,50 => 1415000178209383259906051817327039
  | 1,73 => 2213938187156528419779743200493899892
  | 2,34 => 50038573616253578511541229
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
    83932265 / 10^6 ≤ predicted true ∧ predicted true ≤ 83932266 / 10^6 ∧
    106396020 / 10^6 ≤ predicted false ∧ predicted false ≤ 106396021 / 10^6 := by decide +kernel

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
    largeBill (during (scaled bothRate)) * 10^6 ≤ 84 :=
  (sufficient localRows mid high).trans (compare.2.1.trans (by decide +kernel))

theorem three (localRows : Local false) (mid : MediumChecks) (high : WideChecks) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 107 :=
  (sufficient localRows mid high).trans (compare.2.2.2.trans (by decide +kernel))

def startsAt (k q : ℕ) : List ℕ :=
  match k,q with
  | 0,29 => (eval% pairList "!0#iqt6NybUn]1a1#X#EuKF#'nZ&Qg1+cr>g(7FO1NeXP1>}qo#'YFn<;[F21gxR?Un^CuXIc<T2$Yx#zMx&eo!RIeP2*T=ioaVa2]g5W=.23OKYZhfQ+=G4X+K2D&XG8a8UFhC2&}72fYNAMxe1G#=o;Cl3#EyHw]4f>*xh2|wX3$Ps/}|NJ?pVpI'x&3&>q]~i[Irnh**c(Q3)'LH<]]55bTVW4>r3.*jGFl{.,={Cj^bq33n_9JDn}Dzrg>?M}3;b}Z{t@x74=,yj&l3F8covH9L^9]vB2&E3T(o}|pePt8~[bWz63grI404q:7?52]0nY3~@AA|:*i16z:w6!+4#>;$;(b{FaF{&*Vbv4#bS6mvrA4E5x+XOYc4$0%UgTOX2k0o?i+>i4$cg41A/V|0Hr0gI?84%B[;6Z7,IopMr*/wB4&,hPq6px7#BS<2AQ?4'#3^8fgp@|:ksX!BB4(&$vi:Fet[WjR0rq&")
  | 0,30 => (eval% pairList "!0$B#GzZC}TCNae1$)RW[11h1)>:7y1/^#l+Y}&*DJLUA1GD?%2lsn[z%*%(1|DlUV)d?*<_p?W2%Kzr]K$2~@pCaF52.Ice+)^NfY:Otw'29A3j@;^L?NT!rE'2P9h)WXZrpN%od[$3#!OlmB;nB{H]ORgY3#x/,#RhwH)jNQ3'I3%NsHk'%hb/+aZMUn3'~uA:44S;T>kMKTn3+pR]OO!)yeN:+,Q!32Ml|AUBdO#'~P.k03:Ln?ay7c'P>r:O(O3EL&)s5mnMy=?nVKy3T4KxGH+@]$O%LR@$3iQOj!8z]5Qf3z>5Y4#%B~etT]6b?k8*7RU4#EfvbIQ@8wN<~x#pV4#nh|TeKcJF'Q;],g'4$BZ=,3^&K:V?b3>h{4$~VlYDJNT36m1w4iP4%i|b($5KkC@Q8_jTo4&b5gR.o8G;HvO]LfY4'hfd$(@pI3&o]M~*%4)!%NTLh6;@^L{ip:T4*JaLgc?kok|iE.x'O4,*4d=a#C'fHUAFJbg")
  | 0,31 => (eval% pairList "!0%*{Tg~C)KJA]v1$epu1^+e.[f^4r13HY:hjM701B/t}1R(Z3zxWIH'7^iu2#:]wf~^CO!Z1)D=2&U+QL0@IR:RK'}<228.5]!0T1[sE>6U2A1)y0:YDG0tV<~s2bja;M<_VTPvEa^K3#EJhEnwJm]|qX5as3$_.]+_m_N4JzNv5x3&o_|.;!>+iIei;Ai3*?uWh^/J,+m;(0:g30_Y;8OEb8XuJV}rj38P;@tk<}!l}AftnE3CZ]35a*][=H7p2hi3Rw'VyCre9qnCR0^W3iHer;;tbuF3)jf#=4#'>WeryklcCM2alwP4#Js:Q:SAX5u^&O4Er4#xR^4IxVFn;<N#8=;4$RoL8UZ(B%tsWM%M$4%;HZ{C<LW}s4m~LD>4&2'T^KRjF7<=s^(Dl4'8ZA+/IARp#j;40[94(Q#oyeqXBO*uy.Y_p4*!=f8>=Yu$(t+&r3M4+gROiv'.iOWI%b:oP4.gqG:2+^'DMd$B8R'41%JFpXv~_t|@=3Po243^P(om4>Q,Ulk8p>]")
  | 0,34 => (eval% pairList "!0(|PEI:|@2*N[!1'w(QU.o6]k)r(#1F,c[#BR'I.Fw(c2#+loCaUdUA5(SJ;2$e@y~<tSfYMj8Gp2,5PvSU}Fn_dY,742FA@AA(Su^?jGTv_2mujS8$0zu=QXD_=3#eFS=+$Hmc,~c<6_3%Rd|&#vRWiJO{?dO3(s9EogDNoHpvnG>(3/W4ESy{(nuBVe>2Q38jR&WP*lq/O|,6v*3FqKvqznSYK|J^uma3[RGxDX30KP$v5u~Q3zqNC:7VQM78y3WO=4#G5EkokP_<X;IvrK44$!?x#D]?|n|>_ZE2c4$l;yRxv2:VSt:ltb@4%mNr%pq_K]6PQP?v>4')ci/Y!WYR^F#=kXY4(a|+]%BL:a/B%9i'%4*[_.=$5ukLokK@Hrk4,~Frv2?eTcusnXant40o)%a7H$m{3AwUw&n442m]kf{xJd6%4'06~48+uF*=MOH+mw$YpTm4<bn'K)u.gO.kMoGSF4A|2f=h6S|4E%c1,K[4H#cyfa!b4xSqU]Xdp4Nv2w{jjng/5feWp!;4VbJf*Y#t/~/{dCt&k4aIAMSY2/%Da*bSIA,4k4c_HdOGY]1M|x0%L")
  | 0,44 => (eval% pairList "!0wzzyS|CI]^X|m1d~Xl#ByJ863zWt2&%&+j/RcU<k^Y>>2.3$5o6i',,YmI3y2@Bm<d!@dAWGl?l)3#Ig}6~%kN/FTT,eT3'd5uJwifFsdiwF.g30U9^vdWO}NJSbk1W3B_CIyLAmY>eTW<)M3itj[+VBp%GRIp$6A4#S:*'2,F(@jM*;zpZ4$ranmu?bQXRLb#anT4'![19$[<qR4;kLpe74*=eal#Qncr8uDM<~C40/1lF9xZ}e/*yZB?l47!)RI=;N*<utOD}^k4@KfEKNYi0;Q(i)!P#4M.UXzxP.%Csubsbpg4^h:1woK0q}aq|%5{u4u+T7Z7io6!oa]0NsF5#4)!^:adZ'wIZnUy*)5#UYgRj>D53*;r:OLsa5$#d|b%fF6^9kaqk[(35$VLYqC&*1E~G{F!0*:5%7~bmu6o}=HR:,MyE95&#Oo+Pp4p?{?t#XbC|5&y4YJO[2ML~msuc|6o5(!BzTKUXtH,5F}Ngh)5)8;LG51X;a~n3<nUUm5*^:hKbW]Sgz$xTTG}Q5,9_kcD7EN6</7[,dW05/'n7/5k4hZ{vWoa)xV51+&i=?F$RwogB'lPWu53DeO3o@?'5g;f*hD'@55v.?Ackr23|W/?o&KH58cWA.]S5jF<V@<%VGA5;jC>p#G0z0?k8Df:vU5?/d.aM;3[X6:b<1cbG5BnnA$3&#ibe4yuDz%x5Fnr_$/U)H]bj#eh^7_5K0{Z]cb70aK_wIzzEs5Op31A]45b!NK>/'S.h5TsR>Ba'lz~b+%UG5/J5Z;zsUv/m1?L{$?jvN5")
  | 1,29 => (eval% pairList "!0$t}W)j[+y5Fgi1$*Z+O01M(2n?I.1.]tt^5N%kzyE1x1C<2WL0zpjKY,f_1sA^XxN4&zh~L~'2$vmo~=Su~|M]WF$2+LbJ$0C{BwCOy|X25>q;Bjn/joL;~vi2Gs:+K.1Ui;jo[|H2nLe/N&@[S>0:1Rv3#U7&:TG00*J][#P,3$nm%&FL(1TGl!k~B3&q$2v3&*orih&=q^3)yH[:xbNgA>DNL$m3/MZXj~medfqMRv[v35uarmOM8D^3QI#n|3>f:4s:0quv]MBtW^3JTe||zX(wy+X9WFb3Z&+Bq)CPuF6S50LV3oy~V14FDz^%4*~+f4#,'A,,w4g]Y(&buCw4#L;,R;tQvK:oE{hJ.4#tQ$aA{8ksc=}b;w#4$Fl$CA=6O5[i!tcJA4%#0q4_B$EM[ufsoaq4%gdOPojzz?R'55H1o4&XWb5+O~#0R/J8QZa4'W|8?ypZp5Zokj[<~4(g'R,306]6Yh6{iZg")
  | 1,30 => (eval% pairList "!0%r?C?=)y2}'FD1$iuXe/S<2Nr?X}12:1;p{'6E.V{At1M.zWxvw!W!pj>^2#/vLaXejUl]CGc+2%rtL32s}Ll#a7#)2/d0|RmH*uFxUk*R2;u/uyklQhizwzsa2Ua}~_Cp,gJ7v2s+3#.f*&ra5oaRA76qT3$2%1OOp+Z'~9bJu03%x{Rk[{|1Do:4h._3(j+3+Q6wehqPW5,X3.+%?CxVP%?XC3tL834Kv[B=/'EE!lm2nJ3=KpUe9s$huL&.z2n3Io6TTIkddfiKsG<{3ZFlDv2g)f+bY.s=,3r+_Cf|X1S{wxgG$!4#1~),vic~6/DkDB^~4#U33tGW6KQffg]e(x4$%vWR]Tb,V1=z,Ue|4$]NnOOqn8vkvH$+6^4%C?ki*R[5y8QiB@5l4&6t(1m|l}t<v^[tcW4'8d3=b3:JIDq/0zMM4(JEm$j0dDOP9dH<^H4)oVyzPAIPu=DKoy2q4+I{.],>Cb~G8J#9^84.;8Qoo0+mS'b|6aeh")
  | 1,31 => (eval% pairList "!0'.dhfDZIJTZ^<1%]!2DsM?jgz?&Q16vq1_8ushMoxo61Yj8f#V<SGG+r_R2#O_z!(C(a0;5<S#2',Uxx_6mXTSzhxS23~F_g$]AX&t2_+{2Dg>$>hX@OTDWJ8g2jK<VnEtxm5$5+B&3#UGT(]s(9>Fgn?^e3%!D(GZ|7L={FO8G>3'Lyz8tL9:{;:%O6#3+HsIGRqcD83ye:2?32M$:G:pyfSnR/#!#3;A7CaD]L~>knc#;^3Guo{fzE_fmQhRkhI3Y2,';4gQv~=n#9C$3r>FV)XiKz|+=OvjM4#4Z%!z[BHv*Qy*#EZ4#[S0qud+;M}/21,MT4$2_8x/T(+V2^D_C'{4$qcVIkug5A]6U!&|u4%bNM<c2BQw*%t#tcB4&b|OFLk8@.,?&MrX}4'u6MaPtn$6'h0y=9r4)?COLTs[wMKOPeKD64*}[k~MlM~CeAwU%v>4,x?YMQ<EA&}>'38I?401j$8p)+1y=}.86n942fCjJ77^hq6isW)!y45]R#ApUICI(1PTZu%")
  | 1,34 => (eval% pairList "!0.ep,pb{t0e*,@1*%W/RfO|JmhfwB1N6IGrnTb]_vh4|2#>YUBN~A|mq6_x_2%;u)%um=kmhv!K#2.XA/<xN:{mJBRz^2JrTE<zc7<.lR2n~2wPG'C=%XyF]$f1M3#zW^++!_}c%cM=Sl3&$P;WxXJ3;pLNCiL3)q^4Xv2&6Y+!1{xj31F%yuQAQG!#eR>c]3;vd*hm&]*gKLL*LP3L!<wKEg9L}az$Oh83e[:tpwk2X9]cR?Af4#**I{[Z6Ykl~x''(i4#Y+u+SGM/{s3nz9)b4$<iI:2x9do2ZW|y]Z4%3QB|tgTurSs8+Tw44&A6quVfPIJ?,gaR3n4'l)mha3Bg$a:QCRWH4)Xa95M'De0ISr46J+4+mqFvC7f,l^]2h=(y4/NmIH#Rc|GBB<MBx)42b}tY72mUg:~Zq||F46N){)3v:FXcSbYN8_4:x!Q~~jF0/llc9eN;4@)n*PN<:t&Rm'*KI~4F%eadUxFTGZX!+7fk4Lr%Ut?PD?1%HCCHP+4TY13;$aZjxW'Jo_d74^BNtOtgJm+7d%N;D94i2JtK?7;y0AZUA[y44t/G6twX4]b0N3oWcg")
  | 1,44 => (eval% pairList "!1#[!<.Z[wZ{nQXG2##vi>*Lh[]Tj)Ee2'4_~R@(BzLU#ooI20eW<M3XC0kqmYBV2Ha3^GEsD4:;dvnk3#bWV>e$Ls5!=!Bde3(aFB1y3w25uymupY32xbXhW,X=Bc]=K~h3HB7UBM&,c@F0TBka3vIp>xl^H;5$diJrY4#nUE?>@CERurgef2|4%Epc[3ot}]G]V@;EH4'wuuK|&3?@Vq,98o#4+mPK>?;_.mu>jo{ei42Q(wb&3m[a(CJS![%4:Y$q+CT;b=_p_uMH{4Ee~htinB=Ch0&$Nf94TZtYG.QHv|0@vPz]s4j.o;ZG8q~2zjTzbB^5#&2}t:H1hy'aI1hIb*5#Fj;vTndbzgg>pB:]q5#o~y1G|*k0.%0d9#ud5$D%&eL]g54UL/1egV85%#+~zUmH=Ix[wLubI_5%kRloCqSPQ,5:_/u7P5&c^JSI=ywCIN</r=Vl5'is1Xg*stCMisQ23lA5)![dDZ}L)lp<:r}_O?5*JGS'BFbkKBW_@@=1g5,(c(y;d<s..nn_bP0I5.x}yigWF9&e%ZiEQ(D51$n1#l2sNXp_x_RgzB53EaH^lHHgpe'39=(I{56#'Dw{7[]e8i+{HWg(58xKxnw2&tFouK6yc]z5<0>VRnPDw|:@j:]5Y|5?c$i8/kk>#ChbL4@tS5CV!@Y9<!tDlby]%su15GlT|25s!p:H$hZ0y1%5LE{dj/lZu^6]NVd{I)5QCKN0F9N(w5#EMq]eY5Vf2doVt>S[sG4(!d't5]O7|6IaTohkBW(Qr:J5da^_|mTl|A,g?c]7mB")
  | 2,34 => (eval% pairList "!04c!wQuF#LlI_v1,QGz/)3&LGva991Vu_PeUN??ZZh>d2#PZQa+Q8<P<%}L42%tNdS{b:Fw/w$Q+2/yfZt?mJoSf3BF<2O%AaB_P44!tk.z{3##!,'OdFObO0N*UQ3$0vmN?a.|%kA'{s_3&Kpiway?1t/w!w;z3*b{skM655;(KPfTM32xQJ(lP]%:_H#ta!3>VHT35sUz&tBie!:3PE2G{4e;pF/y]<3f3lP.Me&|T'lz]@hoh4#5O+89VXb*D;;eZgj4#j?BRk|>?xQ[q&]3b4$RCujr%pa#Qd(L+G~4%QK;uN,d}5F_Y,,Js4&kjcWYx9zwDx/n)}s4(Ezc<[Q>Q[^:)hX$E4*D{@ZOK^8$S[{wP=14,n,}E;}bVI.d2q}Zi40i)k<18$tuQ#%.n).44;kiS:_dH=GK}EF!H48JGkN!SI7m5P}{GxL4=?C:zr$V)PW%[+ATC4B}6m7@E>)%aKCbj]_4IPeb_p@Zfcw>dL05U4P|bG<,0!{wu(DtJ&D4YL!/g}vUQ3h/.b4_N4e$X@:_Qs3/Gq}a4'(4ojC86@dtWfdnh0/g94{i0g699pkRo,$X$^i")
  | 2,44 => (eval% pairList "!1$SR6#^w?5(%XR12#FjsvTy:'aJR~yZ2(P'V;VTA)w5tjSA23H=}+S>UjI2M^mY2R51>?)h(}9@t0|i3#y[P]D]k7f3Dnlf]3)Wqc@E)Uq7N$)Q<&35)>P^9w=CFPzN_[b3MH3%QOpJRUa78+@|4#$R,+}XL2pMl}C[pw4$'r[Up>I,FYp&HO@94%qC2;'7Y7SVHH^M<m4(f;}^i$tdCmZ/ZG^:4..xtZ8ewLf6zW>AjF44Y5ke&>U~p1(I{EtE4=izU}}2g1?=Lp0tl04JC29wn[jkq[:G<.7n4[6*}@g5XG56l]LTq~4s;+JtjS%Z/Yn+y}5Y5#3UJpFT7oEYVdOX}NL5#W6vGcfo.nP*+Ub5h?5$(MAoNet8RTFh$kixT5$aZ*fgdAfVBd<5%nEl5%G$AcI&|31JZ/mSdZp5&;1B~:LLUg3dJcrb&45'=QhFN/wq%3|;V;Lvk5(O_]7WRy)mpf>PgIHq5)u3ks?n=yYbuAHgVvG5+Oeif|ZeV4tW^a>OVl5.@w%iT66In[g*U+O)n50HI0@CA=a0s4]SeSDD52iwmAEg0$yASGwN[fP55G'*>Hl^UkG}XzOHo858AM^|!n6QTub]5?m&>5;Xkx&5:D@:,Mp0TqXb5?4WEWSjruVRZ}?19WC5C0Fv7NB;,/,V<w#/ZZ5GMg(l[b~P%_96oEYI&5L4$^@n>v@BYXT^S?a'5Q>_|o+w7{MpPR)yXVC5Vp{SdTju<7LboQ@G[B5]n1R3CeVy:R9(c@|#_5e7JIE'i~YcUuPy.(tT5l*th=xi.R(N(|S.!<u")
  | _,_ => []

theorem startsFit (four : Bool) (k : Fin 3) (q : ℕ) (h : q ∈ loads four k) :
    initial (Event.width k) q (startsAt k.val q) ≤ price k.val q * (Event.width k)^q := by
  have fit : (loads four k).all (fun j => decide
      (initial (Event.width k) j (startsAt k.val j) ≤ price k.val j * (Event.width k)^j)) = true := by
    cases four <;> fin_cases k <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp fit q h)

def Continuations (four : Bool) := ∀ k q, q ∈ loads four k →
  CommonCover k q (if q ≤ 32 then 9 else 10) (startsAt k.val q)

theorem localRows {four : Bool} (h : Continuations four) : Local four :=
  fun k q l => byCommon (by split <;> decide) (h k q l) (startsFit four k q l)

#print axioms localRows
#print axioms four
#print axioms three
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Menu
