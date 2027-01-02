import Mathlib.Tactic.Eval
import Uniform2754PairedHighSlices
import Uniform2754PairedHighMediumComplete
import Uniform2754PairedHighComplete
import Uniform2754PairedHighShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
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
  | 0,29 => eval% decB90List ",%%8@z@Yiz>8b',$pmu>tN9sJ?XE0,09B40}yR#q6P}$,EHGcq?RFM0L$x&,tFX[la}Ws9Cd0M,&/db>*s:e}=I~<~,/4z_.DJ9<YW3l]>,8T5r>pbs|+%qj0u,KzzU#`uK4vvK7+b,s+*u#kD7lH0;/t4,$_Uc2~|yMxoLzr&D,%|_}FI:.I^gf/D9w,(.2dGF;>d0q.xa.D,+Dl(Lz<MZ#_NK;=k,20f5{y~$JO<3*^pS,8uvMOPvO?ZSkd3_y,B7>S`@YXEPz6i6aH,NbyA9CqB@48WhPhq,`'&5OvW1.xYH:8~(,u)ktuK7E%}xeAaki,$5_7%F?0>M:F'RkGc,$Vbph&;%3J`OV'wJ8,%$7JMuhlA6?9TUa5B,%W>I[*XL:qio$9K.Y,&9'T35zCzM[f*@u[8,'#c7tlW)]Pq][|%os,'xK&4Gk2Hio:}8+Vo,(~U/9z8/#612~3gBL,*9BOPTw|bKK5g0%**"
  | 0,30 => eval% decB90List ",%cd)CIN/;=9`F,%IyEC+Sg6&?LGF,3_Utz?;mZvQ{gJ,O/_+&J<jjaO/0p,$2o2'mGzN<.^.oJ,'3QUbx$?;?Y1`LP,2d.*N?'j(QO8kIf,?VWc/&0yh^8ahgQ,ZNlP3rOL;02bh+i,$6Q`LNAzx(hf^m^i,%>=&9mYr'{tBnL2:,'0~%>5WQlc|ck+||,*.Lez]O0$9TNr%ZM,0_kwgD&o<vnHZyjC,7A1M&DW*XvA6fy%:,@j.CKt_C~>QZ{wLw,Mj'`yJz^Ew(BpDZ|,`6>6DUjs9oi'V[ga,w'%OpvS$3O}f|hVE,$:J?}qfAeT@qBhm_Y,$`S^DGaBg(/:HA'sb,%4a_n6TEa#RaD#OlZ,%n<Xz2pJ6^/Vg.bBX,&Xma#UJ__tG#xv_nt,'QsK%8gUxVDMS4V'm,(Z.|z~~6scHUlxo3|,)t;4%krSI(9seplXH,+F'jQw}2/O.r#YZa%,/+CXptEj</AzbVEbL,1(|VIAJGSxE'eZ&UO"
  | 0,31 => eval% decB90List ",&WJ')_2t}k|jA,&2tN'ku`L5zg>E,8%_a#+xp>|&B0L,[U];Lt~^axxi1H,$RZDOaTrP@e:?$x,(UaR.VC{V(6.+t},7I+a7OuH{C/)Z4&,I&|v%N2N(rw3H5},o8X}nIw@VbZ@P*&,$_fC707{S&dILR@9,&3)siV=InqG|H9X6,(f~M>u*PWK/v(l(+,.rfD)nIJ[2ql~8<8,551bgDf0;uoVzSpw,>M^X(dKB_CPE__ec,KZh[#^JKeStGcS?g,^c]?59.jf@|L1:?z,vz6oLo@A';3GLv&2,$<h9o2Qd&}mygy/PJ,$f])4cwLQ#{yc'C3>,%@;<@'o5%n+Ju5sc=,&%N$B9o_XZ1=Kaw%7,&w7Np>wl{JFR.@*Mr,'}WruM%r:|+D2<`oy,)<hX)rdRW=)Qn=b+^,*l&)6CTs?R=RLy0xf,.WnlG^/dAEN&sESJU,0_V|8t4LGk#Ne{6qp,3&lI<d{^[Li$'8n]b,5l*:ZU^d'|TPmWOfT,8w&cXZ2y^o+mui*qK"
  | 0,34 => eval% decB90List ",++k2g4I5I?8Nw,)uTZr*pnMOOB7a,MrQc`NbILNhw(V,$@$ZuGSPhMU{sYL,&F22qg>jc_plmik,20W}#$i'~*j**d',QVJQ7kUADg|s']*,$#S1:a7(~PX~@sXR,%*xsL%GTPl)&)J&[,';05XO2ybyqto)3',+7vKR]IW]?Ryz)Mm,3}D+aHj%zqoz:p3(,>sEy3^:;;%]2B2;^,OTV<:fx[Za8'XKb~,i#N_>tT[lE)/l0'c,$1dFC|ycNq0*BH}/?,$bLCo$[EVj5BVq~k.,%HMl|m?qqQRuA=8t6,&CGM<=0FG~s1$DF$B,'V<kG~ca2BBSkiOCz,)*Sy@rCEO4HA6hn3T,*}|<KS)~A%XJ3bGuR,/AhGRUUqt'6AbzdDr,22B|d:^t8X#'1s]*a,5TS5B'knxaWi+j&t[,9UBt}lt|=E=D18>Gu,>;(cBU3GFhV:i7O(u,Cf4lp0sE^'oAtGM0x,J&@lSM&'IT/*#&;pW,Q=9DPNOl4nMW&e=<o,YQjy[(g7ZZO}*KoIG,cmqQb{{w+e`WBG}Wb,n<E:ut{D[&5L2L{i6,yz7N+Tx}5YPeSH`m~"
  | 0,44 => eval% decB90List ",$(s|bqwGRLoI=),p#k9WyY@Lv|AsS,'epmZp(@K`>a9j|,2)HNlc}{640I=/S,G[m`>_=e+Cj$TqH,$eZ*?GvE/nEwCJ#?,)mbJNW3<&}xid0*g,5/:Aeg6G~ZGxWJ`q,JU0s/]Yyn/2mskMp,wX|jzm:9y(KdR:dp,$p^k%1`NI2tr3mwv4,&JswM`2u])`<+VPX`,(~(Hj?c]DC_mm;kij,.x82WvB|>bM_GJt%F,4e2A>UzCTT{}bmlAW,<wr(R1.m0#h<2/XK',H8h`_+5=GgMIM[dsA,WFl0[7k`V}^p~:{)g,l;KxQ:KSE5}o4X~O+,$)lSF<qIAa1LaPoqXM,$L&zif{yH^@hY&>|[7,$u1E(p[7[@^@]gr&f2,%L>]E`swj]PQ1j3Q7C,&.kA']d?;>_kitf5v6,&v|+wNg;BzntkZthLr,'r=';2MMa7n2IYk98j,(|2w}5ln'/@Vb0+(0?,*<1JsoteH^YNh0PvsP,+hjKjQQG**Ah>'B=Vf,/M]7f9+N~a|h7VcD3p,1H>ZvX3rTV_bBhAW1Y,3YF?$0O2BTX4T~C_R@,6'O}ot)2mPRpe3Rus/,8m7dZ:F?+g$*`wdFK?,;r1%bq/uOW9usfoIb_,?9nL$hIQ_g<R8imJSB,Bzj]d]='94gSkq{O[O,G%Pv)RrQeJL@Ja$m~8,KOJZS6{lH?3'yk)4X%,P@zX9yZ~Gn;(W75FA&,UVIc'YhrZ`|L5v(Mb&,[8*FLZCw9%{ZHN^eQq,b@4=k5]o7)Ktdx+[WY,hpnsjULgSbu%_cF[@]"
  | 1,29 => eval% decB90List ",&BH}<l6x28x?L,%K*g%1CH+'_f55,2Ojc4_3`#n}tOW,JE^0VXvLE*Q]U@,$%i*PE7?w*s5W%C,&O>'/DD|&(_Ap5&,0<F8@g(.X41`k%d,:aVu1~C?w7E2CX',PL'mc&/CgJLeU`k,|?vC'gp+J0cA'Ib,$qLej}}g3[J<$M~0,&CCX5XGImu6=1xb7,(gS+YOWG=P&sBQul,.H2bzx|]b=_aU6}',3iXmYbC=0k/+JYU7,;D^iX[7`XTH5V<'O,EltsPaQr6E6*=[>',Skf<v'VQ[^x_(dsf,g.CjzeOZ$bDu(#De,~^]U]8'|3)~r<E?9,$BBq>~2ldzA]1pl2;,$h:F|eEm':hD<I]U|,%;N;|=4#M)U}O3B.+,%s5`cT~wx<X>2$C{7,&Z`Ec[&SR`@+*q2zG,'O429cJv=Ctol*3.Q,(Q*.?4G_WckEE*QHz,)bj}{(~]>n0ZKg6#&,+'bR#OOpx3^=h#x.g"
  | 1,30 => eval% decB90List ",'N@Hv$&3wS@#D,&7FX4A49_X4r97,6b#`M<&lq>xH)U,Ul^p0yHF.d[nlm,$E/Re{M+h$bL]e},'`/hieVQ:O:L6o7,47^j)JWkBV8C1[1,BX4`84ZZ$sW`>Vp,aqZJP3Iaa;I`$1u,$CadN7`)Y7q2wqR6,%Wx`Wou=MfZT[nSN,'`x?pji8=KBd7]@O,+$L1w/*G9X_)r88v,21Y7jA~LUW|`o{r#,9`PLQhOMW*g_?f`S,D?j}fNR91<AgtW9v,Rxv3^|q?$vgMCp&c,gT=RmXkW;P'BBU2',$%79QLzMP@+VIIc~S,$H4ntZl#IELswzoaw,$rlNu|Z>o6yS.lbwG,%LQRPl>L#JPXt/cAF,&2rW$Wvw5>*e`n?Cf,'$SplRu/(0H$I~GPn,(':Ey$89;V[{eQ/*&,)<o/s{vYi2>b|Y:Qf,*d3+ydmJ6?BxhOeS9,.E6G8}V{PpmI]^x{Q,0=x2(n1g)h%BLWaN;,2OE`6TRtw*(~JwP/."
  | 1,31 => eval% decB90List ",({YU1:wMp^03~,'8BwKWA}m5kWo7,<**(c1>96xhsn},eNI0(HkB(?*e6S,$lThRCk##SMYg?p,)8f&iy3sX0Y0ee/,9R3R7Ea6n'y>wKL,M>WaL:zTOCOh?|I,x<4)K8:HX%%7W0`,$rNobqiJ$OKlO~x~,&Wd(#P<kK(ls{vm;,)P)l1Pk@]2Bc@Gjj,03XWDn)6H|g1/CJ+,7A71t%w}5)<jvfhI,AmwSKEh12D1P4CGG,PaCG_(4w)d]>ODh8,f+6o'lbM{boEjpLM,$%MP^qeU2BAb0vThs,$K?KInL+im=?gEntE,$zB5J}oi'W)RD3;jV,%ZJE768RRE#lYOw+L,&IZDJ^*w2+&}/e|l$,'I&P.E$)L;A&?#2q.,(['&*o@;o]BKRZ/H(,*''0hI8&zds$qMkx>,+hXUyN%Cif^`%*[Jg,/h=K(iPhAjJL;bO$<,2(py(eV_[Ab}LQ`Z+,4h'u&JRiaLh(a]N:u,7mgF/'N=V1i_Y+FB],;>gA}q69kDnuiMbOg"
  | 1,34 => eval% decB90List ",2}?rRWC)nb8Sj,.Gf>N`9mQ<u$?/,W?k8w25fU.tl/B,$TgSOIt()B)R@H|,')N;/#eAKjk$~MN,3sD{2uvUmWe'^sW,W07NZ)cxho%[_34,$1+g*|}OLb/Qbjn',%F0'whDa#uLTs8zF,'p~9^J](N=$[?T2',.Fp[H@rxI9;2B}Vg,60K7:fI3$}1aOl&m,BY)^3L}BAlzU*PY|,U^jR8+|Vky)fo_|',rYbz51xWLSW.GU?&,$@5|UDZgTZ6o~~AZ%,$w]uM~SAn{#olg=O4,%gV<qGbMg<sA(H>fZ,&n)?:08m3dRAEF2n_,(5fiT{L%pM>$NW3.l,)xQc|*MxxOoFbynPW,.*kVlEHHly)q&)}g@,0gBz'fpk?1EN=C4B_,3y>yZ;1VaQ<c57wqD,7j+2g48U{cr(#[^X/,<?NPkM1a.T4;mmrL^,A[Ge]40:Nowl5kPD$,Gl&s&9GNdy[bMMHV(,NvjYNEl>A9Khl%/K;,W(&IE'(r9z7&;c_MR,aAG~+*A@wIQx9dt#b,kkJLv+pX`(VO7~b=Z,wSdf.D?Gy<3p8L_Wg,$(^l&D83@urGy5}=Dp"
  | 1,44 => eval% decB90List ",$s|sVp)}8%Y/JV,$6>Zl9o+kC.UAu2,))odFWF8af'K1Us,5&er(+/'ix:)Zt[,QL?DvN'HRV1YLJ%,%$XS4x&7`lvW;NEV,*{=GyR9)VRPZi=TE,7x[s|Y2o9|Ti`cwg,Q=^l<IYDtB{b_Mu7,$*KDFCLG:4>n%q&ku,%4W~/.Bmc''g&.iNP,''a)Ri{w=(q=3Y#;0,**Eb+{L_2`sA$[d1{,0fm3[PBZnG({)@s;|,7V/R)Jj6q+oBcqH]7,A8yVM8gcZp(yvj5{4,NSY=sl73jLX.tfYC#,aC5?[L1(kew;(]u?J,xaWK}h_flclOUoF^r,$<]*8w&>aT|@p:u``i,$cH8MHe./U6(e>Q('J,%8@2(p5*~n#_ID@8[M,%rh0Zzvq~z=fx38P_w,&_5r_FVHm/gDhQy8S6,'X6eM4D4qBJQ$nbZ1*,(bGy;h:>7`C$`)_*p6,)|LmB}X[_:TZ6i@>.2,+O*f2*z=;z>24hVu(5,/7)BXmZZ~^K)|8DbGz,155YLP:s_^>An{b'GN,3K9q&VAeB=L6~8MKrx,5|$ykmHFQWj~<Bsu=X,8nDCVpTu&?sob~pj;6,;~$<Sn3UMletHqc#Fk,?Rjqz]k(J)U{ws6|5W,CIEIX1b.4O:jSP1s76,GcO_wRWB2@=Ol:WBVG,LFj#rshrX#Zv$aS6A{,QPn#o'rn^u7)@El7o3,W'1aYv+8xQr0yuxP7i,^(8}4:0chDq:*7ckaC,dULJMF{@mNcXFA[c1@,kS.U}L4oExIy~I(8}N,r~L^]T2HyYhhC(0%cI"
  | 2,34 => eval% decB90List ",9jt$*7qDucpFG,1;~vx7`75|H=~i,bE^s~9$m9e}e0C,$j^]tSSR;b>bKj~,'pB[A6sCre}.2@3,5W{aw@Q>3#K6jau,]?iHz^`#4mb9)+<,$;GZEy^7cPAQow)?,%[|I;cVmo49k_&A%,(D@^hvizFAy']ca~,/FO&$2Po_0MA)OgE,7z}zQ)y%GHImr]U<,Eh.71DCY}hUE@A;.,Zo3('r&.jI;dyf@x,zg:=;jvqH[khsUR6,$LQ)e$0k);[#LN9R',%/]4:T=)KEU&@S{~(,&%/6h.IMoFgGFSa2d,'7Oc95U+NgD4>397),(fd'LcRe1[/u1W~m0,*_8#xMv07zUJ;lfq*,/$wQ#C&C`8Tq^6gJi,1y.&d~|fVyxa9fG]#,5MLnPOcH}vh#p8NL8,9`|<iTB;E=}p+]LFl,>^}U.rMl_/[+gg`h8,DO(_q.L*h|Xr]_x{R,K:~S374P2byrMITtE,S'fx&iYVu<Od|DMQs,[}CGO&JvG04A^Mmf<,g/}.8tPdKtF1;m>W$,rWnt*Q68wn7=~[6WV,$#J%4yCdtGU7|bik0q,$3hd@dv/ocbuCSL?|p"
  | 2,44 => eval% decB90List ",%yCtmmMCl+f|EX,$^MH2=S3X:(iYF#,*ZYd#Hc+{7_iIpY,86LR@A@H>uIarqJ,]f0P4X3IV0=1*zH,%Ap4+Y<#`#Y3IdGy,.'IHwfED@L%hj6_H,:Ou/&MvUtm`NWSvP,W=nP*)H5fi]~S^'L,$9Vq_>~8v)>@4=]0B,%N{OiPFK6)IbP?W4B,'ZjkK8jlHX3r7cJBt,+&|S<.D+E'c.Rh{j;,2A&Uaet161Sqj0$7e,:'ZV2B2=AwB@=y&vL,E#s`DxEU~eubWxh9R,T(vq('%/I0]:nAB=i,i8aiej64uF~]HeFF8,$'YwfsP|g4=Ro+6dfR,$KJx/'(@./;:9Y{p9/,$w)'E~64A1~$KP9|F:,%Q}68yIY(`uG?8#/ln,&9f.NnIWp5zIx=KM0a,'.y[|[}Mj.qmQLwV2s,(3EkF6T`g'eAim85al,)Hmy~9V%YPfyt))8|{,*r/lFiHOv5Fc(N`eK$,.U8Aq^M&Ph6c{`}]4W,0P&q<>FOb|TfQt'CRB,2dWx8=G=Mcnyb9|4DD,58lEf~Iks/)f>Oh?fe,8(c8B;55AbY0r)e_/y,;;:iI~yd#'Vu?4E2FR,>mJW`+r$Z;|13&0pxm,Bh2[}i_k=#Ih:jjK#>,G+BGr]922movgRJ2A(,Ksm+(}<ub>WU7_F{mp,Q.CsWqJ4jB4)++a(Dt,Vmd2[+s=saBKVaVDpV,]~Q}9<I_Gh[<:u}KlL,dcCMK28BAMn.nol`@M,kvd8xx3gD8OOP{dB;H,s`}&[(u*z1(z'pF.b3,{|PFR*d}T+T7{SAeJ*"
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
