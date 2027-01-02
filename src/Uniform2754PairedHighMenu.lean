import Mathlib.Tactic.Eval
import Uniform2754PairedHighCommon
import Uniform2754PairedHighShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Menu
open Contacts Finset Batch Paired Paired.RapidRank _root_.Alias29.PairLite
private def b90 (s : String) : Nat :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38
    acc * 89 + d) 0

private def decB90List (s : String) : List Nat :=
  if s == "" then [] else (s.splitOn ",").map b90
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
  | 0,29 => eval% decB90List ",%$]|mld1|#<Od,$pTc:H?/UuG+oV,08+w9Ex)j|$n%D,EE<tpVTp];(lK[,sGmYUn5dOAj('E,&'_d^2i2fGNO<me,.~W/r`NkBxy$PC7,8>S1**;:vq9Ci'P,K_[z`IZ#>^a>bp(,reU0r&7J<+*)jeI,$_+>=0m_B#mb@Uc},%|/*J1_SOWPAiiqN,(+SaVj7G`_%rUNDW,+D(<;85SS`b+w]vg,2/t~ETP3>X3#X:;F,8t{:0K?d#4QLggAU,B68b/KYQ]#rzN0|(,Nah:7|p~Wmpo&eeY,`%e?.P71f>MNZ?$b,u(A[yeDq:eWk;:Zm,$5]YpV])(a>CmHNdw,$Va*/;T5`5*5%@}hB,%$5QvOmLxAnl.rx2X,%W<Ba'L7`X5_o)K[B,&9%>HLz%$E#YUiAQ0,'#`lwEp/6:_[b].DG,'xHL^[*pZ`G;[@(Q#,(~RCnYu)Z`uYdw`X|,*9?Sw$i8|}|1Z=mKQ"
  | 0,30 => eval% decB90List ",%b[NPht=yWxwQ,%IKn&AIXcwZN9t,3]@DZ18[KZrIJZ,O'}/=OzWz|w[mZ,$1&/wu6mXnxy<o3,'&WF}W(_c5`yX#G,2ERpGPJdzW)NAX:,?/LH|d2cy:UMjBv,YwLaY).Uk}'S~]m,$5o+%@o:/`^L'`l?,%=M+BBh<jtgqT*.C,'0$V'F_/k5?zOiLR,*+@VmWDd#M:1[63b,0^Nx]oYhYf4`?JEA,7?^Pl3yAdAoBF}mQ,@hH?.;Fkw{YmJsTL,Mh0J9gIcWT$}K`'P,`40b*^`3)01Z>x1v,w$^^F)Vv2mjHz53*,$:G`lW`UT?iVHG<op,$`Pfp5R*ie|E(K8H=,%4^O%xE4wU9}bzL;7,%n90%*z/X$;;3xgIi,&Xiw.mhVAlOkh4kNY,'QoFG5|/q([b/:16;,(Z([rbwF*qY7+3RJB,)t6Pq3W_9z/l&y>f9,+E~j`:b'a*|wGoa|a,/+>;oxSe36D*8_D~V,1(vun]4RN{4C7N9Am"
  | 0,31 => eval% decB90List ",&ULQ}(%SqX3~Z,&1|e;uzMWCc6g@,7}[h)gK_A=nVqD,[KQGaXLkNGH7.@,$OIM}6.Jv5R_&tY,(B8Kic#0WHM[WKb,6nO>SP;oh@4?656,H<GKzIcf/l]B~H),n9oAf'GeTx$QG#S,$^R]rIyoa'0yJG9k,&1]2fd>:}Unx$iC>,(e<a^[J:YiV@%DdE,.pdMB3^t_x36@.@F,52m^G$7t{MBUQl5r,>J{D2[160ib0u~)9,KWe7moi+DMNSMo<Q,^`6ixTPXV9=59h|3,vvF:/}Tbz6X{m:v:,$<c}@A=oEm/'@Ay]a,$fWExAivJDS:DaR6W,%@6+XEg[Si|cUGq9@,&%HENU/#LD)fVvZn(,&w1A<kdBsx4N(:IF~,'}Q61|Pioz{Pdr<05,)<aEk^/hJj}Ghmf4u,*kzA+[Fr3u?$'jqCV,.WfOD>TMe5wN/X8>+,0_N*9}GG?ySxs_2<@,3&byLz8GO(+~+xoj.,5k|57]G_[]h%[5$d7,8vx&#TF{2B=Rj4ECC"
  | 0,34 => eval% decB90List ",*|WXNa&PBv5F?,)pJ&mVJ.u1d4>h,M[77Xa*]fIE?/I,$?HX$TCgdCSE[{N,&4T2#UFQG;vTx{l,0y.0HUqfiHM*YnU,NAR]M&_epfG<S}R,{:KFK>Fohqz_Os$,%%Tqyo_t.S0AqIw|,'4R/V_;W6{ktln%R,+/y)E&{zytYf:ObZ,3sv7.T^rvK'8{$)3,>hA?P^|B%z{S3tHD,OGjg/B_UWoivrFT>,hpp4&%arsi9)MrT?,$1Rj$@v&Rfb)U>|2`,$b9^v22MT&Apbc8zW,%H8s|h44UDgr7cPn8,&C06|Fu7u:kQQ1dBl,'U}*yW4%^EG)pAB|z,)*7d7e9t%a%fHeHwH,*}]F^UvEf.%ro}@gr,/AEiN+Y$4:+D~mX^^,21xRF=C'?zBH%xgE@,5T)m>'jb?cZjbbh[~,9TrRHGLh@0Z[i}=79,>:V;%fn{1mP;Va{5(,Ce^9C5I^~yhJP<u:5,J%g')E{/k=&_3K(A_,Q<[G((Rn6%*'LD?y%,YQ/dxXb0K#QL5.J2',cm2}<?WlYu?kF~mP',n;^J$F0rcu@#?c3)^,yyL@oAvU*&9LFMtzl"
  | 0,44 => eval% decB90List ",$(rCDBs`*~}aqi,p##[NpW:{`c2#v,'emA(A><n2'u>:r,2)?V<Ie>2uE*6PY,GAmBZ][C2YXh(}o,$cUH9*GgQwuoRx^d,)h.cqxSrv=L@Ky@_,5%sLn{}Lu:xKYhL|,JKoY/3;')4N'g*1z,wMUbcu5Gm/'jnJ/g,$pP#n*l]=2H}xqN)',&JcYo.4k$sd`++j4y,(}q@Lk]t#Z4m70:nv,.w|)FdO+GQk*i`L#.,4ds&3?zi1]4)Z7:6G,<wTEXFaL.dXnNgL<i,H8GC?[DT&d+6C}>3V,WFF}Y&}dEVwhQsY1=,l:}hz3FKD]q}0MM{],$)l$|r3A4EP}<qI=UO,$L&HzfNs&eK=Wz?M^e,$u0ia6W%%Hed&u5#/=,%L=|7/oVF@.iI>4m?`,&.jZ{l).Hbb=[3lVSn,&v{Bht$S55^WU'APXC,'r<8sE|RNT&5yq(UI},(|2&;stR{15Bh;~kZi,*<0OclOL=o]wUZ?iLY,+hiK%i'n6m/*xF']}G,/M[1C&mml;8<FuXP@A,1H=NmSM4[n3X)s4TR#,3YE+1+eX7iarM5|HlO,6'Nf1.[YDU@_l(ie9@,8m6F(Bl2u~{Z(WGto$,;r/^>jf6Jfm$Bh%jaC,?9l|jq*0%&j3@uP2vC,Bzi+]X[dtjt=|T$$cG,G%O@6EdCZr9Y)5`;dP,KOHyu?9wi/c.o_pT1*,P@xqwvbW$`D'ln[>**,UVGv0A:YG(hN%jC3$t,[8(T#4L%b`LDVD/PfX,b@2Ewr{YD:b_9q5.%`,hplv[c^cjj2M'*(0=h"
  | 1,29 => eval% decB90List ",&?}]Xf]C}zuR/,%Jb*MND)|b(8@%,2N:Y=Z{*~8foZ),JB$_~Fcj<=TEB1,$$Y@6yoRCQwq59C,&Hgf#W7z*'eKVZH,0(ob4'e*@Q5Z]6o,:IMoGhpI>=iXhJf,P/#WG'|eO]_=.wZ,{vBlgDBozUk|ZrN,$p{{oJ&LT(;(hDKk,&Bj|drDPh+N0b_/d,(fq}Vn1t41k9d1FF,.GGH[Sn'6nOBm}:{,3hdc]UK38|?A}&$s,;C_4Bp8V6=R8#VK[,Ekj48f**If`/lN2$,SjNp$^wfOm^>7*|i,g*z~?etrpgc].t3C,~]*oh6K}sMPxD3d8,$BA3)I~jS5?GtP1Io,$h8Te8]&veVM`8{i4,%;L;23c=zbtpO<6;5,%s3OouXjeSw7|GR/u,&Z^$CRb^:R}$7}.g],'O1[}O#'`*]Hrw4De,(Q'GjYR<vP<I=}nF$,)bh*oPth:B_8WS<eU,+'_I}'g|l@OJW`BWW"
  | 1,30 => eval% decB90List ",'IgUAoY<lpq<5,&6[/$c_{D{<[~F,6_5L%Pr|KEhG47,Uf&*ivt~$1NyP(,$B~Ba[N)rmHbNjq,'S<rLTv_#a0xh&f,3qs3?+0n~tTJH_#,B.D+ADGyfBD{2A2,a<$Td:wKg;_;8Na,$BzAfMAsF[6=Ky5{,%W(>'C_aax%L5UDI,'_ufWCkzYwNd{;h4,+#:4+whu%&hN73.7,206_.N&Lv/y~HRD$,9^v+Py:/QXDfrtjn,D=|c*6l[6sz5qKR:,Rvsif>v:Ig:>**=b,gR#t*Z(a@G[=U7a[,$%4eT#=ck9kJ7GVn},$H2&RZ|Rm?LNL{#c[,$riJ.6g#7;Vr2N|(V,%LN4?/&4f.u2D@waJ,&2nxPL>Q`{idnfkMt,'$Ov(J*a]}6_LnExq,('6/5v#.WH7H_zWIO,)<jUF`+g8p^m?3I=s,*d.6$:M#8^[f/?F8L,.E11<{RAb_?EH+%`|,0=rVV_k(+6E9{kiLz,2O?eceQUbF*jN$<<P"
  | 1,31 => eval% decB90List ",(s*~uNJ&w'TTB,'6x#A.Y<9`okm9,<$z@0UnrI(Sa#q,eBR6mu+~Ub0vGf,$he{Q^J_T5h1<[h,(}WN}i|Q'KWp{m2,8sPYj%ia@9TWJ~I,LL|K7s>DVqcU{ep,w7Hvr[MTVgtLJop,$q5&bpwM0mDGVYkF,&V2._<U31V?{<e4;,)N:TnMl$sm@D^B}i,01KslRGR{_MDf.MQ,7>ft_;271{|;:ri2,Ak*XWBn`EIWFZ%)t,P^0bDT0{tXed}r}1,f'Y>RQ0EMY$`rtDB,$%IM=#_#QK5/'Iiw#,$K:z;>JJ2L_/?UJIj,$z=9WyoVVeppq?.58,%ZDwp:u7u?_W(O@Kc,&ITHlf:e)>l^|uh.t,'H|#W[gDi?N~Tk3#W,(Z|$+E[u;O#r84p[x,*&{Ur0Ac0g*2ZiBT),+hPGofCy7C&Ypf>pE,/h4bU&i'0K$(nw~dG,2(gY(5N5]=^y4<BsR,4gyx]JV?5)(BA]0fG,7m[lQR[%gpwTz2`8_,;>[/T]>InKf8t=;.4"
  | 1,34 => eval% decB90List ",2HkmfAIYco_eX,.?HeM(WDVoY[JX,V|Q79cq#;(hq=Y,$S~==Bzr.2u`U)j,&o~2J**x/cMz*[&,2VL>gw}e6keGp[q,S[HDdV)sN0$=W)/,$*O9@tV.&(0`OOVT,%@A.?*y_|%1K&G(Y,'it_V]Q?GW@>'3E8,.>?]ojKSJo:~f&P;,6$B'[`+1tv)QsvY.,BM=Vb.g>)u4E6(:P,UP1nk1`9k0qY#m>),rJ.%tL<N5(Vs+tn@,$?~?yJGnsIT|qV.=/,$wI#t0iF&nw6[VZ^*,%g@':J)*<e&e<V<n6,&ml[ql=UT3;w+(y.J,(5JQ{r1xrq*+RZM(H,)x3i6XU{s;w*NGQ3m,.*Io=Liu/Tsq~.BEC,0fy@hdDP_'Msc&2ln,3xrA%6t9ACoBBKLbd,7i]M$4rYcI1^Y*rHx,<>{]cL0}:kAnnp_f),AZq[]I~8R=e}.}_X4,GkNNAM?5~d^?H#D+1,Nv2o|I<Xzi8C^hxaK,W'G:n*FCA00jp#.Ma,a@dG#JcCf{FQ##o0?,kjcE[Q=*8V>~9aWa5,wRy1jt7*Gn|RdSi69,$(]|z{cVVjwqYWhFS9"
  | 1,44 => eval% decB90List ",$szh>c8)S=~7]1,$6=]J8z'.EpY^V*,))k9G4}(|Nrd2@<,5&Y+{0{$EHaX)IN,Q'4{DiAzLd>P(Ev,$~;C<_1P`WjM@k_R,*u'm.#cr#V<w5`g(,7pLE9NG5*qH?i{Yv,Q3E^H}z)fEwC7x8M,$*>l2F]X]~N{{:3p3,%4Hv>?L1lIU<_8I;+,''N9S:;`K('%z~.=0,**0qG@ZQfkJd?]W>y,0fT/ab64VL8H~S=D[,7Un$Qu~y+0X$aSc6j,A8YH&)iPWLCB<Jo=x,NS68^oN.M(77)6E8i,aBh/xydD?iZm1D&|F,xa)xajWj'&Jp;{L#7,$<[U4@'F?#a<.k7<Ov,$cG]`OHEov$Us/sL*n,%8?QB?;.#AuR?:Qju9,%rgJhBfD<axcD&BGK$,&_5+P0Q}~z$:*Mv%u9,'X5toil=+d=XIN5`@i,(bG'$fw&8Kf^2R.ZN4,)|KqD+L#Nm(h|Tl?uS,+O)d>?@#O<IH@>4?fL,/7(:gFTs=JNR$hPf>^,154KS';A+2gNFbg%7C,3K8[{01;$)NgsoT#X:,5|#_Op&PpBA}MKAs@j,8nB|~9R9Fu8xVEw<*O,;}~o`yqHU&f4.S.CV^,?RiCkD'7i>jSScaH6J,CICp+kg4vE}ZBx%`PO,GcN#2s%JlzE0BL7W(<,LFh>r5'`x`pfVTgiWc,QPl8[|}t8Y52AtcBD4,W'/n<PcIIcIj8oCSzP,^(7'lv(|XvOnx9zM/{,dUJK0oCC^Sr.YQYAZ1,kS*Po]wnW2jwX9t%[`,r~JRi^.myn&_*xVOf&"
  | 2,34 => eval% decB90List ",997j+319%pLwu,137;p8+(CJeJCF,b#oOnKe#WfXl]&,$innFu;I~*gBY7x,'U/m]G*$s]gq2uX,40nH{ua$M#5M'?5,XPyMM)U*Mt]Zl~3,$6IPLmOLE|y}1m^<,%Uh*4Qg#=ugDV3p5,(<eV}O:f43|ahh}7,/=F%mqqzW<h>#LeU,7p:ohEYbCU?p3l>$,EZXkhJ=cwS@psGW_,Z`f6|1QdSPCu4AZi,zUhy.~jEft`Wnfn@,$L>H|>{`q`[N67))#,%/G5F/tM*:;I5sb^q,&$qj;5dU$S1@'z37=,'75bw@lHs?KK;sw6s,(fFDN}L1sX8qJ0wvi,*^rQrm[~+>I=8ot&f,/$T(uR~bnqSNWN}K:,1xbY/_d~7*PwvMMxY,5L~9Wo$4<w15chL]|,9`ON>nN]*UfFpq*Fx,>^MKUMKgyRfyTd@3n,DNQ3D7tZC(fVP/6.o,K:GXa0T<$('8Ch5a{,S'*O;iOLwD/TvMs$S,[|`FwbY6>C?|DB5h*,g/;Q;zP?<mms#4oX1,rW'^wHUJ~x8'i;wLT,$#I8>^(iiTDnd.*Yz7,$3gqi6NHhQcN/}Sx2P"
  | 2,44 => eval% decB90List ",%y@{J&msokR6Rl,$^L+Vq(<)@+v1e},*ZSlZ|6MkkeEUob,86;3%;9z+k(r6Z?,]6>+s%?'+Pbit)h,%?6QOG0;Pb^^d4a%,+|OC3+&%1Z<Ws?t),:FqQJ6D.E$$~`_0t,W2S=0R;9X$B5yu$%,$9I+WI)JR_uV[Marq,%Nk%;~Gm6)DNK?Me6,'ZVFuSS+:GOYV};1{,+&ey'Q.2({_eRJ$4z,2@hT4_{cKzbni)jXA,:'<rp~jU~HiT*9O{T,E#Q't#*5H5K(RB9wR,T(P+>F.Q3HVXxV=ch,i86]tp'8u{<:In>hw,$'YG}`ML;4dz>T=86z,$KJCTb0#STNA:?([dB,$w(IhD4mb4tnUAOp<U,%Q|QCb>4Y?GxOU9u~C,&9eD1M`'Hg(lyPf)Sm,'.xm#`^KHr9KYMo[q~,(3DuZ6kp%7vt/<Zha/,)Hl~:wiDd:WnYj'5}s,*r.jS+MjiT7~qnnehr,.U79gvK<o{)S7{6toj,0P%bl2DZIQJB;'SA=r,2dVc=pMftmh]Jm8P&w,58k(:pp8C:WBy#4@BS,8(ap9P^)n];CI*{mJl,;;9?`>vg:By2&K0BH6,>mI&6a2y`E{kc8zi_b,Bh1#oH+FgMCuObT>~@,G+@d~cLi}/#uGaZgdR,KskBSIjI)&<hA'21g`,Q.B&G.s&WCN6n$/_4i,Vmb:p4bX2(*yad(dkD,]~O~y[bJ:maAs|}'hI,dcAHeb$mb3?C)trR$W,kvb+uwC0J5Qm|n7r{d,s`zqF2=stceT@SOqXr,{|N/73~R(ZHzYby;D["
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
