import PairedDigits2752
import Uniform2754PairedHighSlices
import Uniform2754PairedHighMediumComplete
import Uniform2754PairedHighComplete
import Uniform2754PairedHighShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
open _root_.Alias29.PairedDigits
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def price (k q : ℕ) : ℕ :=
  match k,q with
  | 0,29 => 226460722425371602206930357
  | 0,30 => 336412494545078067901947112
  | 0,31 => 498524880769517266030655364
  | 0,34 => 1612742835569347885227170493
  | 0,44 => 62661262663148180559695239422
  | 0,50 => 4801552304112540377078486347362807
  | 0,73 => 7107943354528510883894720457990740485
  | 1,29 => 37551255590168530533302758
  | 1,30 => 53919738115093742063780532
  | 1,31 => 76999965662741825200726472
  | 1,34 => 218550361590984694478276669
  | 1,44 => 5252308622107006266653887824
  | 1,50 => 1415000178209383259906051817327039
  | 1,73 => 2213938187156528419779743200493899892
  | 2,34 => 50538483111010725977230742
  | 2,44 => 1051226686958870606627339004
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
    85162260 / 10^6 ≤ predicted true ∧ predicted true ≤ 85162261 / 10^6 ∧
    108586244 / 10^6 ≤ predicted false ∧ predicted false ≤ 108586245 / 10^6 := by decide +kernel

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
  | 0,29 => (eval% pairList "!0#jDbe[7CBWum[1#X9l75S!XN4&@r1+dxx_4M>VSZUsS1?#WP1{nf?l8of%1hk<qwxkn<w4LH&2$a1Cr?Y{p7(x%q(2*dM;=mV[e',zMGe23d4?47WxL?_x@~r2D?7hVNLcw|w{?M72fxOJkE(i[|g(RY$3#F@CXMEV2150]j:t3$Q@V$xOBrUl0=(^=3&?F+)1M!hnosUht>3)()Kna#FxSYZVP]k3.+NVE=d<rOqA36|^33oM);Z%Qbi4u4}*.3;cu^:_+A'kNhd.=?3F9eV:v37<<s7_'c:3T){yjUKQO@|F4;A73gsaq=Q4#iQp>_ic&3~Ae2cku#2O:]!GcG4#><Rec}YdKJ]x%2BC4#bTr>Z_0=%/(<_iy>4$0'Ab3q}NHjtJ)XZ$4$ci+w5dwmiE{#&ViU4%B^A.>q[h&SI|pMC24&,jf6JdcF[#*jjAn;4'#6#B00fUw{^]7RxB4(&'IpECxEYZfs//hf")
  | 0,30 => (eval% pairList "!0$B|m9whj]P?t21$){}f:;ds@.Lli1/_}9*hsh9S4EF11GI:f.~b']r@TS71}wrp<HU3&Mm(BZ2%UGwFLOa~c&Om)H2.e<Sg%9,w*+M4>p29e$*jW_{Mx:1{V(2PfHnPTVp:hQ_d/j3##)2p(;{Mnqe%VMF3#xp4?l=c?1doGvty3%Od5==m#wQllOI:v3(!rncH^X6i&Eq=|m3+q^n*RIRt6:O8%%332O)nX.Ae%<16y=*t3:N;m}*w%feOxM(|_3EMc32u0YSwm9:!pl3T6=Tp^&DGWD$LQ1[3iSSpKvRY,1GD7_Jm4#%E:,X=4|hjvCmg|G4#EiF9VT=q.K'ZwC&%4#nkc+!s.0Wi'zQ52k4$B^9GMm<6[Z%M7hYk4$~Z!C:|^F'zR[:;3e4%j#/zS*U(Qz{Xuwsu4&b9M0AvQzc#WKfLps4'hjcyqW+JZEPXYZm'4)!)i:4VvQMpC(@h.d4*Jf#a&+$A*,pJ>MZ,4,*9SmGwu/3&3OH;.Y")
  | 0,31 => (eval% pairList "!0%,dS4csarV/];1$f]>4A*tLv,U>m13L.a_YcWP{SSk,1R2LrbYQGA#l9i~2#=G4(bv.HCq?5#)2&gxDYuOrQzf>9sF22g[wTth#MVTb@4V2Ao;8y39I|8N~i6o2cZUr0J?cFWWBPMm3#FMuph?l=JXO~4X/3$aDnM^}D#Sa,&bow3&q/{EZDQrYu&d*LR3*A[1N*NH:eO{.2}m30bY42'ACCO#H(_hX38RUBF5mECt/ZHbw53C^8#eQP}/a$XpfN:3Ry}y<wI90{f?s$C93iK~G#Q4bRL=PrsT&4#'B7'UuoQxUt6<UzQ4#Jw<6g:p:(}81lT,G4#xW'j%>JDj&0>ySC^4$Rt=,L+BL)bqB'2DI4%;MtOmd6z[x1B8kc74&2.:.0cK{^pf2)}I(4'8bOcXQOSMnAeiGl~4(Q*Lg_2,GFyDE))Lk4*!Dp7/yz.r'{Bf,Q:4+gZ*n>$M>4z39i,_94.gyP.Z)6pZpB3Br=}41%S!3(#<&|I~$>4Gt43^Y41Oq:Mw^LjwVMk")
  | 0,34 => (eval% pairList "!0))HOlndl=bnh21'{TF>X$wpp#=JI1FA4XK[qe.fv@Mn2#,@zkAJMoLjExC:2$tV5'k8lg&DLbd52.7WfdN'xLIy!k;?2I+>yLSu;[$Mc;<i2qU!lbn=5'.3i]8=3#j!_,*d,[*d9vgtw3%XDFT/A}xt(MwPND3(z'q'aDQXMJ:#z$O3/a;X;8BU@$Ak1&7(38s|d?Jt!Kv'y[cD/3F|E^HP[UJHB.PO0!3[_x?!bd_#5jF3e+d3{!boD)'TcWyF?#8V4#GEEZGdQFeW_(EH=14$!Qn<5;iG[j%#6L?M4$lOo']r?kjJ6kd7Qq4%mfoDtYU&2C,hAfM/4'){vN6_94{TH~U(0#4(b:Qm?=M5/C>ElLch4*[|tc&<?MBylLQLNK4,~h&MEAMNZ.+hKt$^40oKeq!J&4&.'PSUcG4435tM8rG^@~ZuW+Nk48,@9Z]oN#te/ue>zi4<c;XTmYw::&Xvw!4#4A|_}+[UdR&fh#Rw:n4H$6ze{=}'1~z0Wv674Nvfe{hIRsBU{Zs!ay4Vc$A:O.YDH*]=z!=P4aIzwBwIj|>!gynEsc4k5Aybut+k1;w[{@PW")
  | 0,44 => (eval% pairList "!0w|Fv[i&zxXMC,1e!;MOB;8O1rSL42&%)1Fl@k@L#+I=f2.3,!W?GpB$Yf?ET2@Y=5cYt|Q>&ffhe3#KO|,)/S6}mP{a~A3'h|Xz>g,,c7sqRIQ30[Tr4vhkBP!Z4?ZH3Bh?f{~(n_}Ao3wzz3i~T5lc&=JVZ!hdmW4#SEr[I(@UpdCpsqwz4$rok&sfKMxcOwpUJb4'!mNo).MB|{gV/>GL4*=xU=V%;Z_;L^zFHu40/GH>mqj<DV&j~}1R47!C((Vx7w@L6p!Bo^4@L%#wu:{0IpPHzlxH4M.vQ&FLdb]tW/Y88*4^h]R(=,c:x3B*PpJh4u+|4mmf:ik>IrFJ)Z5#4)ME|d>stn~sokmQa5#UZ94sDiPgh(nU%xQV5$#eRHfou3}(3$jyz%%5$VM5m)zp'~k%0eW>ip5%8!A+>2KmJPQGHCt%q5&#PQrB^,?iyM*o>0=T5&y5BiW:t7$Gft$}Obl5(!ChSX<3GXiCuPC,wk5)8<?022TOq*)]K&)m85*^;_$1F'LV#G%OKq>y5,9ah0wUP%h=hMJ,=I*5/'o8S96J_,E97g#sqO51+'oa*WrpVt!oGFPeX53DfZUHyHAXtC,!<!B/55v/Oe~~NdWp^Y.,98W58cXVQC5+X;%Ydw{:~b5;jDY5bnl;VnZ#xeU)C5?/eN!MMg.^q'&7*c1|5Bnog;h_0OR){f6@WXx5Fnt,/H,B,5.!r6scEA5K0}.TeJ^#9J<[n,o^y5Op4e|GAP_t/>RS4O(U5TsSwZ3>Z0zg<HSSh4H5Z;|SC4]3j~]+<fk48+")
  | 1,29 => (eval% pairList "!0$w.2,RxQ5f#<t1$*|Q:)yah[s3x91._79!X.a%S1:w~1C?@t=@'iT~u|w[1tBGar92.3;.%z'2$|M*,M23c1%[Fby2+[r$|mQvJq[85Zt25RoAdRDA%,H>Ld22H0DzL|wy0RE}EfI2nmMMC2&_sjPLn393#U]#j1AppXHeNpzx3$o<lJ(V@Adx8e:9I3&qX=k7!j8!DH~SX'3)z(b$<f<V>DEf4Wm3/ND0HH=j(6?mORK=35vRMgMx<m*7&Fa,W3>g6Hf7HYZ7)bz7P+3JUlBD$??Lz,vXnU/3Z'=G.waHIB9<#J;33o{>m6>to@^l1Z7Gu4#,(k$)uj0~jB%PR_O4#L<cW?s!~[WMCC*4'4#tRh?Icze>$.,.2RH4$Fmu#!2}Ew68hnLQY4%#2r8mW$DGv^Iq4Y84%gf_>R|qgvwvP,3Mv4&XZ!(IvI[+k3OXF_#4'W~eTm;^IOgwxi.YE4(g*1{3puQozy@rR&j")
  | 1,30 => (eval% pairList "!0%vC5_jsP8R*s=1$jV/eI:'8GGp4112<[JY81'U)C;[(1M4fC?4}5ZaS<6$2#1gvL=9^VEi4F}62%}.}@w77_~bSA.$20![j@I,|w:.vX@Y2<=?BxE7XF#b(d]z2V3L^]D%#Gxe!&r~3#/AioP&+}K;2gj})3$2k(uvbE+V4xT)q:3%ypfC}59PcY9ZVFN3(k.c9MgpsSBE(d%{3.,73&+D=rC'1w^v[34M:ro&w'E7Paq>Y@3=ME43apRK4vnLs,Q3IpzUj}SIj7pwcYu53ZHfhm!:SiG=Z9*<73r.n&yOfZw:EeV(PK4#2#L&BEr/T]cK&37c4#U5lxr8/kBwCjX1M74$%yJT=hR995x7YnH,4$]Qx<Tt<}M2;X+9BH4%CC1(A@#T5$Ek+@W54&6wdd92:DG_@i9|WI4'8h*d3g8[ANu&3F{k4(JI~tjv$|Eq@QwU+'4)o[Ijee8DO|qL_Mtu4+J!vt;M/TT>N=B9Y^4.;=XtN]TdK44t@MLV")
  | 1,31 => (eval% pairList "!0'67?DAw#E6^[_1%^8QnO}!7}^xU+16{A*^v]94VKUx61Yt^3&Q&J>YY=kT2#R|*Rjv.Nzj)%}V2'?r<+[/t13$XFna24SGaBS+0yEs*bQ!2EKn2l?jz&_Q^,M<2kBDX<&eWJ.DD;*:3#VPn2fRl4;3gZoYH3%#cD5~3!<w?c,+@~3'NQ.J893d.C8d.9|3+JdAElQzEON(/IEN32O/gooU/}>+R.wF03;C^8x:[fJ1~U}>f/3GxW&=&UqRJ%,Id7$3Y55.#pdEhXK?l!Xr3rAqBYqOFaR)]8[(:4#4^s5hcZ}R2|jJUw~4#[WF+Zn*j?i?cJ+t#4$2dumlV{g}wSF1^1y4$qh_K|~xo^|R3^JRV4%bT!srK7:4cq[~V1'4&c%Ou4$Ve&nno|>~W4'u<{?o8]!Hf1(7Qr)4)?JMGA([NU8Y$dk2H4*}e;:sbi}]e45PBv+4,xGX~M#9f&Q%0>aRA401rSn[BkP?mFu4?0$42fLnh.r:gE)'G+q.c45][XypM)%U:?}c39&")
  | 1,34 => (eval% pairList "!0/7FL&KsRH@ieI1*,r'[yzN}'ADu@1NP%$~prO;Xs<G^2#?9O]=2F}XE{O6i2%NLDPGp1kl<og_+2/eK+P.z;Ah|Qw:S2Ms(.LRtMUsn@tBL2{L;>'RLJ&=Hf!~)3$!TdWZ#sC:4_BJV23&*WA1$cajO3JR%4l3)xzIvpXq%t~jjz/V31NbS(:G8mR2FLr9O3<#l5CUOJpZrBAzU=3L.y^zC{y4V|L^T7#3ejX=S@'DGNzlsY,.4#*:S{57EPe>c&@Z*&4#Y=uK:x@UxJb~rmQW4$<|IOsW~MWTULFX6+4%3hLHbt21_A9ba~.24&AN1S]f33FBz,Zl'64'lDH9stTth*Y[a3]u4)X}8o2:YSF)a>yD{;4+n3sL<2ZW<J4<w^/^4/O2L8Ag<*TP35$dV_42cETPx8$Uc8idpH0946NQ@?^+GVV3n7G4D<4:xL_6yn'p[3^P},d&4@*>&g<U#xT8Sz#f[,4F&8P?v?8<Pmd|M6Pn4LrX>W6x;'9>d<83uD4TYgs'A28,f<pmf$^w4^C+Sc(<h7P&uLmXbw4i3*R[g(purFPmkd>Z4t0)ryJO_r*U30)&gY")
  | 1,44 => (eval% pairList "!1#[$1F5Wp$Dq@fG2##wZV&;'~=cOL@D2'4dvO'}z5{t#b],20ecUWVk4abXq[TC2I!TseD!2RW4l#0^3#dVgQ>P<8pchTc*&3(fe*^,M6z$aCSDTo33!ahqR:T(AXL,#<(3HK#.5pj/tO*5CEa13vTWBx+U5lW!21EZ}4#nd<Xo&qdB81[wZ)]4%F!zxOS4^H$jQ^NJ[4'x*dTw^mP=JE.nOWX4+mg!xyUeF$XqG!N[j42QAIN)c~NpPj{}<+T4:Y@OUs0xfmrh5/Jp44Ef@g;y*3NW}:~0vFV4T[:+cP/T^hCb^r/:[4j/8NGZ$n}Y!V=f!u;5#&3J|b[5W&[b)O)DN/5#Fjk'5%Q~<(^C0b;S]5#p!NS8Au$HtRYOrXnr5$D%^Mdujyx9]5]+B8b5%#,^8ayDH,3.Y&Ii{Q5%kSOkw3<'H|~0b$]>m5&c_4>$}&O^gS^ux]]&5'is|<#/jnW)LZYfbQ25)!]V)+ui|D8D*2#OLr5*JHKtLK2aVBZ^BEy&~5,(d&{9q^ZCp.R0]W7g5.x~}&[.~ncav#5?hxi51$o9[E.WVdS|.6dmVD53EbVZ[Rhg*A&a8JK6Z56#(X;>m_MfNB5T9L%?58xM5UjQm;J%<+TlhGI5<0?v_v*hj%$w1w7yPZ5?c&0gv$aW/3}A9(:k95CV#kKsx]MnhiHl/6z~5GlVN?b#?2WY/<+cAA@5LE}<16E0QJ%J1/?RmD5QCM+da)'b0e'<H[K;e5Vf4FMR+Y;xAm@mQ6]q5]O9dqIaN|XtBxw:H1J5daaLO52s.y:%)bW7fN")
  | 2,34 => (eval% pairList "!052&;|gGnwTdpf1,Y+)F2;>=ekE9=1W5NJo7Os'va4~D2#Q@4avd$nXtn+xM2&/0l=ke*q!y?_iY212TiV:?<hm.{ZL*2R=Bl.m#RQ9Vx<Vc3#':?L([2a*9,'lLt3$684#[4_n&RbP]we3&RAJNhtt=PWd!!.H3*jhD/grc8A5d:1Bb33$d=2[Sq#]k<?J.;3>c.>)YgC,}qRP~PF3PQQU4W*_n%X&UCFN3l_7J)d42ocvKIV5o4#5a(?5d]DL3k!Kh#64#jQ=sI6xL^pDb$$>^4$RWy?^K54'b@Y%2UD4%QcQ?pn_2)=aqZ,Z94&l&8;BSk&e|vZH+(54(F9]9FgDw02f&7$#d4*E<jM>ocEZi,5J#uO4,nN#<3;:^{*yr2K'F40iMNt(u*cV3TO229@44<56z.Ju(SJ[1Tl2/48Jr(728.jC&;TZq624=?pJyqm{<2qo^xB]A4B}fxe!Dz]msxDL5+w4IQ:n6sLH>>GP)|CRH4P}:VjyUfv>lO,SI224YLZFA/nrOazPne2pX4e%8bCS]A4=11~W<zE4ok%eOD'm.si&{E)2A4{isBXOj%{z^ts:hxc")
  | 2,44 => (eval% pairList "!1$STlt?#=0l9[9*2#Fl#.Ig^dOZH9nS2(P,fv[vaL9jV]|D23HM0kh5B@2ZZm0I2R^aQM82qpC$s<v~3#{tKST'0rpj5t|/]3)^k@vI;?T+!6Kcpj352%AXy4WamyH!nzm3MQpBV>9.JU'Zi|R(4#$^sciykq}Jy/+k4/4$(#d(:ei2N?ua78c#4%qSiEC#Dfudf)n;)94(fO>)~@1bldjc']f!4./3/'Xnh'74zRh'8v44YO2ky>)$nk<Q!fH=4=j;>20mR/E1E/b+:|4JCRSL]4!jgceBOI!F4[6P#4i9{NuPG;{i544s;TH^sPV40Ey,'rr75#3Uxz1cchH1b&TZUw65#W7Jo~^S0.xHe'rG>}5$(Mxh3RgFWY.lgXK*f5$aZg>zg6ysTMAyMKRn5%G%%*Hz$aP68,(_FTL5&;2+CF].fs_zfQClRR5'=RTs*m@[=PJVv_S9[5(OaOx{600iB<$Rc1SS5)u4dwWW:p:xBM3!@WF5+Ofh7'{W1~:kYq1#A95.@x)k1a@F0;/De)q!|50HJ9yvs/~VSf|#<1Jt52ix|Y{sA!}W6~Qh(#255G(@;kT*d710[9O!2%58ANz_UAto_UKPC/lMU5;Xm<M}?,4L!M9B?:o?5?4Xmh7n8fr<jm4+SEJ5C0HF+HEecgTnty,'3v5GMh[Bml7oH!>_hj')U5L4&:Qxd!O2H6_KJ#K/5Q>b^WV_^XhB^SK*D.t5Vp};{S$@aO|)Vv3lpF5]n3?poETauiCUhU3h@5e7L<AnblwTqz|,TJsX5l*v_Kb6qSd.Qb{MK@[")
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

theorem within109 (h : SliceChecks false) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 109 :=
  three (checkedRows h) (mediumEquiv Menu.mediumDone) wideDone

theorem within86 (h : SliceChecks true) :
    largeBill (during (scaled bothRate)) * 10^6 ≤ 86 :=
  four (checkedRows h) (mediumEquiv Menu.mediumDone) wideDone

#print axioms within109
#print axioms within86
#print axioms checkedRows
#print axioms localRows
#print axioms four
#print axioms three
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
