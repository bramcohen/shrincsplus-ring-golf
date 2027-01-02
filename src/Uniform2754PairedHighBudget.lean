import Mathlib.Tactic.Eval
import Uniform2754PairedHighSlices
import Uniform2754PairedHighShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Budget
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
  | 0,29 => eval% decB90List ",%%8@bzi@USX$n,$pmu4*zf78$qes,09B3U2VkYYdRha,EHGb:w&qQCZbs;,tFQm=Mk=;*GNWz,&/d/<:Dp@LKTuh$,/4y/K(*|P2ia6?S,8T3q;B;~1|vhpI>,Kzw~|:sK%03A:c7,s+'j_GG$lcECGDb,$_U_I2ZKZP$kMOkl,%|_xxx]BwH(VTM2c,(.2_60*pKv@&$8xI,+Dk~LmgH}q&~<yk2,20f/+n^kDdLX.sOD,8uvEcAnzCu?[i|>Z,B7>Ju+rIliSvUAf;,Nby7K49].?kO2q*h,`'&(YyFJ^$knf5&F,u)khr{?p^6x]^}dN,$5_6t2i#'n]s[p_n},$VbpXX9zUl@4xi&(K,%$7J>2'{U~afylUrf,%W>IJ#7*%}Xl$U3.U,&9'Szg0grdq7i^*iu,'#c7`wmRW0UcG3~Ax,'xK%y(qglfjjg4C.O,(~U.}16Kger3'UO'4,*9BO886Y5X[A}igSu"
  | 0,30 => eval% decB90List ",%cd(eb/d'u@v?,%IyE'@P>aBtjoa,3_UsU+z19]][ck,O/_'=#9X.BJ$9*,$2n|G~iIs]w$lMc,'3P;iWvrs{jA%?N,2d(X]ySZhO<>V%`,?VS(L?hLz81OF]{,ZNf_D`G+{JBKQmZ,$6QX=S/^~TI.&RsF,%><yZoFJbZWT#/+l,'0}w(>v.0[k6njT5,*.LX~{']jF/~VjWC,0_kix+&[w{lG]UD_,7A1=9hg;oBJHol_X,@j.1R=/kEH'cBso],Mj'Ki=`[/L{1ES;c,`6=ylRDUjQ;tDCNy,w'%6jqaO?HGObHWF,$:J?b2mK~NF_/0>x;,$`S^#zECKOmi%E@$t,%4a_Kuea':GTj?G=|,%n<XTtnm:URyZtrA},&Xm`W7$3:A8EpiwVX,'QsJUe?33'h^Ia8]4,(Z.|L9O:<*~ai0L}b,)t;3OasoaAA}bmVzj,+F'iwGns(cLf+CfRv,/+CX7s'i2RiNt/]dp,1(|Ugig7*9pzP/(|A"
  | 0,31 => eval% decB90List ",&WJ%]MJ1XqQ(S,&2tMFxLQ{gs*Fp,8%_]ieVy*0hZ/:,[U]2nEyPG)<OwL,$RY{P5Uwlv{<WnI,(U^]Rw=z(Q9n*l>,7I#pkO.{xvOKFD2,I&rW?69I3in;y$&,o8KyCfa$?HRk7R1,$_f35QOzwK>'A7k=,&3)`O.Lj_>x=xNd6,(f~6K~A0.ngG=9qX,.rf'DuTrCNgSaW6Q,551BqxOg>')Dw*=K,>M^4fJCRx~hkL;+E,KZh2wF88}bS.=<]z,^c[l'3Q0#@J6WL<L,vz6;}TrhB8rv|F$t,$<h96**`m7%s^f;MV,$f](Oh+2|BS<^['dO,%@;;T{(zKs%m+bc*s,&%N#PgPlcpy)%q4mj,&w7Mx2Dd.#%W7S)t9,'}WqvKei03[~T:qyK,)<hW#iCzPk2EBScCV,*l&(&z7X)'*1{d~#M,.Wnk2iBm%QxhuMWQM,0_VzvD~tEXksV%}1U,3&lGrH+gP{~(?dqS=,5l*9.@Pisv_YHVShB,8w&a~AvsHkEc|'Fp("
  | 0,34 => eval% decB90List ",++j}5fwFgAgmC,)uTS]/=/Z_t#8$,MrQ@OT').9r#Mw,$@$YtSR_6JoTwO2,&F.EKp/i92T(&X@,20<BAgtixLi<pF6,QUXJ0_f:uFZ`}jE,$#R%#P%1f=:]Mi]D,%*wN+(Ibeym's:%Q,';.Mb:/$2CUmSJzu,+7tD3?hJp{xo_W}C,3}A]|LjK'Y>6wW&7,>sC'9}gOiB4+65*_,OTRx79FFzQIjI)Nw,i#Jo=peA[lNd^@Qq,$1dB$2tUh=}Bxb7^N,$bL>yY35`:UFN`IH9,%HMgS#3]AYjCohm5c,&CGG6I5.Sqt0[<8Tm,'V<dcL0JIZJ.h046N,)*Sqz(qf&gZym_gWI,*}|4F''n[eYq*gZ}.,/Ah>g(=ImzJ~%PA(X,22Bs4TMM3#XXtPB'm,5TS)&'73c]OwPa(hs,9UBivW`=D;t4Ni8?j,>;(VLB9K+_#(6sUtV,Cf4`/C>w:h{;Gr}x@,J&@^{`i`p]O#|Fqq+,Q=96)M'J$q[CfvyN%,YQjjAkr1%_<>fZ*ai,cmqASX~iu@`Ac@oX<,n<E'qj<(1ZNUMC:uT,yz7<3;.a=|DEc'fko"
  | 0,44 => eval% decB90List ",$(rCDBs`*~}aqi,p##[NpW:{`c2#v,'emA(A><n2'u>:r,2)?V<Ie>2uE*6PY,GAmBZ][C2YXh(}o,$cUH9*GgQwuoRx^d,)h.cqxSrv=L@Ky@_,5%sLn{}Lu:xKYhL|,JKoY/3;')4N'g*1z,wMUbcu5Gm/'jnJ/g,$pP#n*l]=2H}xqN)',&JcYo.4k$sd`++j4y,(}q@Lk]t#Z4m70:nv,.w|)FdO+GQk*i`L#.,4ds&3?zi1]4)Z7:6G,<wTEXFaL.dXnNgL<i,H8GC?[DT&d+6C}>3V,WFF}Y&}dEVwhQsY1=,l:}hz3FKD]q}0MM{],$)l$|r3A4EP}<qI=UO,$L&HzfNs&eK=Wz?M^e,$u0ia6W%%Hed&u5#/=,%L=|7/oVF@.iI>4m?`,&.jZ{l).Hbb=[3lVSn,&v{Bht$S55^WU'APXC,'r<8sE|RNT&5yq(UI},(|2&;stR{15Bh;~kZi,*<0OclOL=o]wUZ?iLY,+hiK%i'n6m/*xF']}G,/M[1C&mml;8<FuXP@A,1H=NmSM4[n3X)s4TR#,3YE+1+eX7iarM5|HlO,6'Nf1.[YDU@_l(ie9@,8m6F(Bl2u~{Z(WGto$,;r/^>jf6Jfm$Bh%jaC,?9l|jq*0%&j3@uP2vC,Bzi+]X[dtjt=|T$$cG,G%O@6EdCZr9Y)5`;dP,KOHyu?9wi/c.o_pT1*,P@xqwvbW$`D'ln[>**,UVGv0A:YG(hN%jC3$t,[8(T#4L%b`LDVD/PfX,b@2Ewr{YD:b_9q5.%`,hplv[c^cjj2M'*(0=h"
  | 1,29 => eval% decB90List ",&BH|{XEwB8Um=,%K*ftfW5u_B7>p,2OjbPJtj#ql;{a,JE^.`(gPm6(Rr%,$%h~4PvIq;h`^+J,&O=L/@0Bu^9xJ@h,0<DYCw2dmIuiZ(*,:aTh_RP<Z&&tFh3,PL%.zu=/m#d=`@4,|?s&ZztBO/vsd#+,$qLanOac+k(K:n$8,&CCSQ`jg/P1yW4vY,(gS&/n8VLR?3kV(K,.H2[_5H8`18Mh)F$,3iXfFTw{<$GEE$X1,;D^aHmRK])RY%dTX,Eltj>|oy5~hY::&D,Skf2]AjgtAwtd1%),g.C_Tv$)@e`_C^At,~^]I$G'8Fr{`~X+>,$BBq11SC9e`4l[T9m,$h:FmWA9p~@k~5cJL,%;N;kk>6ZH*+.T>T_,%s5`P`*R_We59#&=Q,&Z`EO>2.G5(6.l'ut,'O41~tt)jNdTr2S;b,(Q*.&qlzN<0`LayX:,)bj}c6>>pj5{kAl.B,+'bQf$vI4GQ3[=/nB"
  | 1,30 => eval% decB90List ",'N@H3]|7<;{wa,&7FWpNJUO?v3:U,6b#^n9|gxVO({%,Ul^k[d@oqz9d7s,$E/?NF*8E_~Xk?*,'`.D=B~*=JVq%Xv,47Z#uN@U$a$*Ru/,BX/e{EqAMS=8xr),aqT7d=rn.3`5|b^,$Ca[rSOp[kf?}p0v,%WxVKtX(Z'@:^N5L,'`x5&7RgJr]}Ccr_,+$L#?XpG7X#UZ'OE,21Y'7QpC|'.>XKwK,9`P;rD|sNZwU@s1x,D?jjrAhuGf=|C}+[,RxuxJ$10m0:01_Li,gT=;*vtAr4q=')]Q,$%797.v;obc(JViAx,$H4nVR}T3_Qq7atf[,$rlNU#~t>=6/]74tM,%LQR+p;&Veo+jgQ9D,&2rVYR;E;DLQ=?[Gi,'$SpB9zA'wuRH$iV),(':EKIv21^HZEPB:Z,)<o/Bzh~ahFkj?~bH,*d3+E6%>WI{r)Y@9d,.E6FZu+T{E@#Q4MV&,0=x1I(c2L'nzZS9qs,2OE_Q)WD5cdtr0RFn"
  | 1,31 => eval% decB90List ",({YSJ]4?'HJE`,'8Bv_ny0%NTw{^,<**$tR(3yt)cjC,eNI#^.[$0$keWJ,$lT<2um`(:QAL[V,)8bvu*::?J_;XDU,9R)+_B6;p)HU[b6,M>L[AG57=N7<)70,x<$2{y)CyzI#_d},$rN^_gHTvS{WR'(8,&WcoT|~lmVHZK`CV,)P)RxqV@]m@2roF},03X;+@;Z{MV$Ig)`,7A6k:~ne_I`]1$a],Amw.0:yAAscKCYyu,PaBwDPTHO}X7tk]4,f+6>OdjCtEV2?MAp,$%MP&cK=oaLAY_.N_,$K?Jhjm@s5w=x+njI,$zB4ckAL=]t$D#=qV,%ZJDHU+SeUi2o{?bo,&IZCU<Rp8+^p`C0)y,'I&O2%6'kGE?{sU2U,(['%'=[[1#M9e6n(U,*''/]JAHmbBePPJx',+hXTfo$:[g~fiyYVV,/h=Ij<|MX7|YiH=Z5,2(pwb6j5LB;s8.G]T,4h'sVfHyE4MlZWe#c,7mgDU%khu9GioYt+g,;>g@AGVQw@xw$~Ll0"
  | 1,34 => eval% decB90List ",2}?_h8*.>;d/P,.Gf5s2|2`Ctx#3,W?jizpQm)#+O)F,$TgR9Ss:Zz#/c.c,')ILmC0W7JL=3j],3s$ZwZiG{tv)O`N,W/?&t9H`d8Pq$sR,$1*T#o9rI}T&&0&H,%F.U5I='$s1}{v9),'p|FcaCwGe$?(@a],.FnG8Tj5a1?JF0T#,60HWm6kLmA^q7v*x,BY&VJWRB}4fDFhEz,U^f{2n@<r^r}JWL',rY^tlZC&0:4mLjB],$@5wy_{0o{QnhFKT;,$w]p>$uVCC|{XfjBc,%gV7(::T/Y>+4Ii~I,&n)8mzEWN?ath1Roi,(5fbK}$s(t)x<TkH~,)xQ[3[*z[8)<zz1T^,.*kN;mf{iV8|a<v&],0gBpi[s+TLb*){og6,3y>oS:LQ:`O9Qm9WQ,7j+%q)4sb(ikjEEa[,<?NE(8)7LO=6pk[:Z,A[GX&xAh7CIIOlaPZ,Gl&eY>+};w.<u;EmT,NvjK08)?|Qkd'1Nbc,W(&:/FRUTisxaF3YS,aAGmxldCHtu?ZEi$b,kkJ;n?[?vcR(0GRD~,wSdS*D};1*{ei4$pH,$(^koGW[O%dMYHX<cN"
  | 1,44 => eval% decB90List ",$szh>c8)S=~7]1,$6=]J8z'.EpY^V*,))k9G4}(|Nrd2@<,5&Y+{0{$EHaX)IN,Q'4{DiAzLd>P(Ev,$~;C<_1P`WjM@k_R,*u'm.#cr#V<w5`g(,7pLE9NG5*qH?i{Yv,Q3E^H}z)fEwC7x8M,$*>l2F]X]~N{{:3p3,%4Hv>?L1lIU<_8I;+,''N9S:;`K('%z~.=0,**0qG@ZQfkJd?]W>y,0fT/ab64VL8H~S=D[,7Un$Qu~y+0X$aSc6j,A8YH&)iPWLCB<Jo=x,NS68^oN.M(77)6E8i,aBh/xydD?iZm1D&|F,xa)xajWj'&Jp;{L#7,$<[U4@'F?#a<.k7<Ov,$cG]`OHEov$Us/sL*n,%8?QB?;.#AuR?:Qju9,%rgJhBfD<axcD&BGK$,&_5+P0Q}~z$:*Mv%u9,'X5toil=+d=XIN5`@i,(bG'$fw&8Kf^2R.ZN4,)|KqD+L#Nm(h|Tl?uS,+O)d>?@#O<IH@>4?fL,/7(:gFTs=JNR$hPf>^,154KS';A+2gNFbg%7C,3K8[{01;$)NgsoT#X:,5|#_Op&PpBA}MKAs@j,8nB|~9R9Fu8xVEw<*O,;}~o`yqHU&f4.S.CV^,?RiCkD'7i>jSScaH6J,CICp+kg4vE}ZBx%`PO,GcN#2s%JlzE0BL7W(<,LFh>r5'`x`pfVTgiWc,QPl8[|}t8Y52AtcBD4,W'/n<PcIIcIj8oCSzP,^(7'lv(|XvOnx9zM/{,dUJK0oCC^Sr.YQYAZ1,kS*Po]wnW2jwX9t%[`,r~JRi^.myn&_*xVOf&"
  | 2,34 => eval% decB90List ",9jshg?x?$aXQu,1;~lJ}IaX_x{y_,bE^@kRUcsL28m0,$j^[7pB%s+[]I(m,'p<TG4@yDlg.dwG,5WYBJ;s$gh/x@q#,]>j.|mu@{1Y8xhZ,$;F?{*qU/@Cxr1Q?,%[zkcRfD{M:1(:(v,(D>`H@QJ>$?FGOR~,/FL`ft^}_TO<iTN6,7z{21I[(4>H|4llw,Eh(yWC.4emIq*]YP,Zo/?/mds7[unmU*r,zg5|ozhSG$L#RZ&K,$LQ$p}]&.fxTis*1I,%/].jn~`@Ejl%VmMc,&%/0^bA.TLlDn/Cgy,'7O[M(pLSSA`W*ac?,(fc{{}#VF2Lee6>`L,*_7weCEAfN}mySD%7,/$wH%.YuY+)K4uv$v,1y+xy)NlKt(vj`oW%,5MLcuI%71[6Iwa6W<,9`|1A#h#9FsZ#|=Mf,>^}Hlhg0nlDheM7e},DO(Q^M$Z~{hXadNy.,K:~E&95>IZ/$Oi]Vn,S'fh}tgxV(C;/`/<v,[}C7NumL7{*f(FfHB,g/|w<A8MIX`1Y/{w[,rWnb2W|Qh~<#PNS_[,$#J$|%D8bV8aeb2xr3,$3hd*nDAs9'$kdebr("
  | 2,44 => eval% decB90List ",%y@{J&msokR6Rl,$^L+Vq(<)@+v1e},*ZSlZ|6MkkeEUob,86;3%;9z+k(r6Z?,]6>+s%?'+Pbit)h,%?6QOG0;Pb^^d4a%,+|OC3+&%1Z<Ws?t),:FqQJ6D.E$$~`_0t,W2S=0R;9X$B5yu$%,$9I+WI)JR_uV[Marq,%Nk%;~Gm6)DNK?Me6,'ZVFuSS+:GOYV};1{,+&ey'Q.2({_eRJ$4z,2@hT4_{cKzbni)jXA,:'<rp~jU~HiT*9O{T,E#Q't#*5H5K(RB9wR,T(P+>F.Q3HVXxV=ch,i86]tp'8u{<:In>hw,$'YG}`ML;4dz>T=86z,$KJCTb0#STNA:?([dB,$w(IhD4mb4tnUAOp<U,%Q|QCb>4Y?GxOU9u~C,&9eD1M`'Hg(lyPf)Sm,'.xm#`^KHr9KYMo[q~,(3DuZ6kp%7vt/<Zha/,)Hl~:wiDd:WnYj'5}s,*r.jS+MjiT7~qnnehr,.U79gvK<o{)S7{6toj,0P%bl2DZIQJB;'SA=r,2dVc=pMftmh]Jm8P&w,58k(:pp8C:WBy#4@BS,8(ap9P^)n];CI*{mJl,;;9?`>vg:By2&K0BH6,>mI&6a2y`E{kc8zi_b,Bh1#oH+FgMCuObT>~@,G+@d~cLi}/#uGaZgdR,KskBSIjI)&<hA'21g`,Q.B&G.s&WCN6n$/_4i,Vmb:p4bX2(*yad(dkD,]~O~y[bJ:maAs|}'hI,dcAHeb$mb3?C)trR$W,kvb+uwC0J5Qm|n7r{d,s`zqF2=stceT@SOqXr,{|N/73~R(ZHzYby;D["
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
