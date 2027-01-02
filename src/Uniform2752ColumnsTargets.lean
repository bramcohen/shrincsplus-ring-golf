import Mathlib.Tactic.Eval
import Uniform2752Security2752StoreUAC
/-!
# The 99 targets and the three column sums

`tgt33 k i = (m, H₂, f)`: the exact targets of `docs/reduction/Uniform2754WorkerThreeTargets.md`
on the 33 chosen cells (`--targets`, SHA-256 `21681331…6957316`), `(0,0,0)` elsewhere.
`meanRate`, `feeRate`, `diagRate`: per-cell upper bounds of the three readouts of
`columnsD3 tgt33 hT` (mean and fee exact; diag `4H₂/7` on the chosen cells, `min (m/2) f` at the
literals elsewhere). `meanSum`, `feeSum`, `diagSum`: their weighted totals against the
`security_2752` ceilings, by `decide +kernel`.

`Strong2754P.security_2752_targets`: `security_2752_threeLane` at `tgt33` with `colMean`, `colFee`, `colDiag`
discharged. Its Product input is the 99 statements `hT`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.Targets
open Short2755.Primary.RootGame.Alias29 Reentry
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)
open scoped Classical

private def B (s : String) : ℕ :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0

noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-- The 99 exact targets `(m, H₂, f)` (q = i+1; k = 0 is u = 16, k = 1 is u = 32). -/
private def q3 (a b c d : ℕ) : ℚ × ℚ × ℚ := ((a : ℚ) / d, (b : ℚ) / d, (c : ℚ) / d)
private def q2 (a d1 b c d2 : ℕ) : ℚ × ℚ × ℚ := ((a : ℚ) / d1, (b : ℚ) / d2, (c : ℚ) / d2)
private def q1 (a d1 b d2 c d3 : ℕ) : ℚ × ℚ × ℚ := ((a : ℚ) / d1, (b : ℚ) / d2, (c : ℚ) / d3)

def tgt33 (k : Fin 3) (i : Fin 28) : ℚ × ℚ × ℚ :=
  match k.val, i.val with
  | 0, 8 => q3 (eval% B ":?Uc{u{IkrU3LEGEXXXmhmJU[") (eval% B "(0d&FNPYNmAx8nuY)@Gv:n~VS") (eval% B "&K&24`J?4)d|n/JW3b:XG3~}w") (eval% B "$MeYS:(87sc8]M=6os+4AvB:WpD4&iv#1J$%DdJy$QF5")
  | 0, 9 => q3 (eval% B "4</C1vA#i5Zqo10t:?$+yR.pc~") (eval% B "'.?82}RYyU;ts<d{zBv$OJ3$>_") (eval% B "%oLT5LwW=8'w'8%aMs#>7.z4a>") (eval% B "S^rt]Wsvky$'yOdIVeyRGtRi=g7IDIj'N@EqHL^qTzxi")
  | 0, 10 => q3 (eval% B "$@GB}?n57`fkBvO%8&EAXU?vSTX") (eval% B "G`jTR%/;M7Q2;U|)NtUE)/.iQ0") (eval% B "=QR}7h8vw]@:W'ip<Hm$voxaEP") (eval% B "%+VMTQ>Q^1g'8hwm_9si&WT(%.xo^I`(6r9OGYkVH2nf$")
  | 0, 11 => q3 (eval% B "$fciPbx76R'+XHbV^;TR&Ax~JtM?") (eval% B "W(aUr}RSWUjG+W48*D{y#[DiwZ.") (eval% B "I7SSsVHg1qYe0A$X=a/GH350*iX") (eval% B "$R2W22qC+F2k&7/oS3#w7WBp[S1VzWDhgpnfOs{$S=y?%f")
  | 0, 12 => q3 (eval% B "=Vf9?&u@w`fvWY{xMees$Lp|WW[;") (eval% B "+a?:xv?fp1oz^b~^nSNGv=`/fImO") (eval% B ")H6wt1c}pP#z6%%6;L'$;dK:E.IV") (eval% B "1(8R5:jdh}:7>]|[2<*?aSbdv20PZSq~wfTlr#_13:PC:i")
  | 0, 13 => q3 (eval% B "4;sKhT?:tp6/Pv7nI1Z&Azb]K}T#K") (eval% B "(lwSdf>}P'68~R.{YcMq&;o8h{ACB") (eval% B "'Dw.p2VmpymKH2#J[YWxTqN~C>J7a") (eval% B "'Bt$:podW*E]X801Nj?]YHko[nf0b:qA|G75OB9UF/fXso+")
  | 0, 14 => q3 (eval% B "1r(J7?Y*?b0RYmJlyM|Y|AYiw}cm/") (eval% B "(9&cwGHXCgi4|(}E~p9/k%xwiiFQD") (eval% B "&~`2{UIP1q/*L<dj6}Z{jG%)##q6e") (eval% B "%3yR/wwD>&bn>[(WgG2@ldGw@IE(p]J`}cZYga/=5VrlKw'")
  | 0, 15 => q3 (eval% B "byAKKXYCx4P<(hec/=~G*uQ@Ou'xa;") (eval% B "?E%emz]~.X^R(XeoeJ81w@Ky$J{oo5") (eval% B "9OU_JZV_X=_|{)jUu<orXVw^<9m@1[") (eval% B ")9|6lI[~}%Ywx`R$y)9>zENJspY9l_JBa:62ct&UW^JtZx/R")
  | 0, 16 => q3 (eval% B "HHZ.Dn~o#}Ve.#(Sc5HjaP7w)7*cZT:") (eval% B "58pARXspDH3IxO]Ss+T;Xcn1NUj2a~6") (eval% B "1l4Cy)DQqk#m#(Q)C]Ra)7iZAZk`j0Q") (eval% B "%:T~HA3j~>y%Mf&5cs:?BBau[}nkOH_Ja?]3x;(=N7>]<GSk5")
  | 0, 17 => q3 (eval% B "$<GYp~K;R9^LoYX2N@i|2<%P#Syg<eQA") (eval% B "[Gr~I?B%m<#rpeA0uW3|_R<?/N*YFeW") (eval% B "POwc4+fO;P&pM7VwGnD7ZZkNzGg&)o2") (eval% B "'P)}l^BU}Xs'wL)FGgOY`aCl9|^Vzm>qBZ:BqQ/UxIX:Sk'VE")
  | 0, 18 => q3 (eval% B "%pW.]<o?>D`96nF.f[S70bj<N.fV`iYLc") (eval% B "$Lbwq#rD^7_~l:zzt]|R7AO=2^XqN/g3@") (eval% B "$4<I*j~cgJ<g}'3[{iJnugs%](Y]N)Nj/") (eval% B ")L{'<Y$QL{Yo)064${4;gFD>$3ZCp{T4CWWbxXM4ESZc{=@U~%")
  | 0, 19 => q3 (eval% B "+h9a9c)U<y%W.z=3wp>#RG<C.U>pyonew") (eval% B "'bLjhromRLttmIWxoE+#Tl5~4gh_*EzPh") (eval% B "&po=A(f[voFIrlM`g4yH<i(.=QMNkfP<5") (eval% B "1uw+T4%~ux5_1;GC&wCRNhdW%B6cbx(Cc11Er2vCg'7GwU]+}'")
  | 0, 20 => q3 (eval% B "80w|Nu9g5?zr/S~d_iLP~KM6U%cdf)V.ho") (eval% B "/gLQ')1N}Kypk/j0uLZJp|<X&K:gs*OU_%") (eval% B "+x=H>C>tFo#CFsT264]L}Z|rNIx5g@U}7`") (eval% B "7Ux^<p]@qz6y4]6G7]}tH&x|zC~Le]$c0xMl;S~V6V'M8=x:w5i")
  | 0, 21 => q3 (eval% B "(4_Ceah_^d%TatRh{4ZFvoC<|]Sv~z}g<m6") (eval% B "&&NbMJautvi:BVDRFq(7DSGBVlC|3W2;$r6") (eval% B "%V`WWx'6;3FhA>|ux#65.r7{ip)$FxhV'R?") (eval% B "&Blr/>Iz#`18zmx02D(m+?dw^3Wv1Ku?~1oB^'Lwq2nm9NOkyZ$'")
  | 0, 22 => q3 (eval% B "$GHxA=PERjV6xHqw=H+GL}e[keIWa')<djt#") (eval% B "qad)?L/;9m>+$iE9e:.F^}C7JD0LM~%C&CC") (eval% B "fNkjH8<wfm$<MD:QkH(v(KT3]LN5ndm&g1w") (eval% B "ZDgbqW_./M6Y:xj#HY&kPm@b+]2I9~;qq@5B)m4eRP*mbMcX%T5f")
  | 0, 23 => q3 (eval% B "EkhKaLeMf=Q<U$25ae#4+L%6oFOh{vmGKITE") (eval% B "9|?n0S>_i^XUgk4~bIwXj};6dI0'6gqG2Dgx") (eval% B "7*8y4E1B=K:olxj%`YQ6)Wuc2u$HGpOOydsN") (eval% B ".YdmyY.<^t93Gyt9)HDbPsn|mUwIRjs.^Tty98loJ4hHtsA)4MP#R")
  | 0, 24 => q2 (eval% B "+_YMU?@+1m/2knYvhR7'0K'2IUNvZRL@g~_vI") (eval% B "$fO>y%Ea;9(]Y>*([2Dcst~/Zrl^W9Frg3[5{^Vg6boyM4v'.k=g++") (eval% B "%sfU4Dso||h=Y.C?Pn%kN*({0z9N=Q>BI7zRY") (eval% B "%Q~%#O]<i@IXvh/~P6BpAGeShs+9?N(n7Hi+F") (eval% B "rg_NRbp0/%n?1U%mX4qKy~VmKHA>/5xs*@+OnkEZCI|9*zSVG^s''")
  | 0, 25 => q1 (eval% B "'TW9{5KuO&C]))v0SWe&EnmqXHItD_Y>bm3JB8") (eval% B "]57Aqqh?~8$}m$U$NmH;#HbnE[HC(B4YK;P+lBtLDsY#LekORvuHvt") (eval% B "&0NBT$AzM{u6:BFlO.m0B(K4K$k`>iSg)'3(V^") (eval% B "]57Aqqh?~8$}m$U$NmH;#HbnE[HC(B4YK;P+lBtLDsY#LekORvuHvt") (eval% B "(S.2~=Lu}@pONM>R_N$Emw&Rsl{N?'m_G>elli") (eval% B "$:EI_ddPZ}K&|Z&*%yZlQ#mE]g8lb/`D4rQ|6Xaiteh4#uKV{%nkmni")
  | 0, 26 => q1 (eval% B "7xwbL%?0>LO5:g0}Y33dw[Y%a>=wmcnf&Wl''{x") (eval% B "$kf[d~4se^geeU=K/9:EG?2^x2mN_NAwpn%a|>@z^7b3Y>:Mq?'bH>^E") (eval% B ")jcqmcp5_HK/9?{+X1AS]RYBBolSu427*jzQJJn") (eval% B "uE@DQ*yDnsDr=18(//bc_XAN)v9o9`{JI$B}_2|nZpXl_/fx2%C6_A5") (eval% B "1)Z#2G3{$AxeHa<:I**&sMrrDhq#_qr^`]W=TYn") (eval% B "$kf[d~4se^geeU=K/9:EG?2^x2mN_NAwpn%a|>@z^7b3Y>:Mq?'bH>^E")
  | 1, 11 => q2 (eval% B "$C&K^d_oImpu(ji.('w0c0]eZlut9wn1h") (eval% B "(HP%2KUz8%il'TS}Htof[637O?eA'`{:H|y2)r$0nh=n{([#BDw") (eval% B "o^#K=3W~YFx&okbv(L=x'zwHmhTFt+]<w") (eval% B "XVlml^?o#+LRW0jH=>]TrN:o0zo1fr:XL") (eval% B "1Kg+zylg|pE1DLO8A`WnnoSfVKSp[gmC?s:S/l*[8Va4&xwGi]QX")
  | 1, 12 => q2 (eval% B "OI`wVl1C;VmI1qJeyE?$`|S>)zTC>aVsm0") (eval% B "$+'vNaQ%x{0__CRK]?11IR;PJ1M7;@nwIljrk+8SELjT6W8lqxla5") (eval% B "(gwvVGZ?Q|GJ2C^iMB4wws&J+V1Jm[h;zg=") (eval% B "'.M'a'C(S&)wMr7Q_MjEXqT$%V8)I(;M2@'") (eval% B "Qe<)6I>D88EVJ'xlO&YenqE#.gSI=nYQzZfEok~DzAWh+1/^}1V<F")
  | 1, 13 => q1 (eval% B "$NoYpJ4lfxT@`(8nYKDl6k&+%I_[S=GU5k2k") (eval% B "${On`v{3=1&y^*qbKH}o@^DK'jG=n/$*E29m%7k+DBQ6qX>YFQq&Gj") (eval% B "88B]r2@RkPTN:So'11CN([>HhmS^5=cFX[D*") (eval% B "vFfO1?9X/UnSp[rpcXMjf{OT6QlK8[QGn+Xf$_oqKYE8n]l0K`WW$B") (eval% B "%mIo:7][>^+Dja0XsNA&[k4((`%M`fjW3ke0") (eval% B "5)h?9<'/8v{djAjjC/>zz6+R&QVc&x+t3JA1mT3jPA=:ixDoPBReHs")
  | 1, 14 => q2 (eval% B "tii$E$(|CK3IIqM{dZ77j68#$0|PS@f^ka0E") (eval% B "dgH05.]0bBJ)3o7fmyXDy<?beYAwxZG_ViOTlhq#<ZuJ4L6p'/}8QM") (eval% B "1M{;az04U|Uy:%HMWmlX[kxS8)=$SQ9Xi;?3m") (eval% B ".:`b@uu6@bRN%N'1uTZ`z>i&~_')K*Ny_KBGH") (eval% B "Av052JKHFlV)pof]r1Q`eDg>|?.Ah'Y{Rx*Z$YlV/soY0/(8.v(4}OK")
  | 1, 15 => q1 (eval% B "2%ia=l5C5+fS01x}/3p?#lkfGn{@'YB&ej|2Y.") (eval% B ")BvngQlNV|?J7K:)CU_;`(JKphXB{KNvKG<UD[{p5G5Js1lE>Y(c~=UV") (eval% B "%7BON@D5qHY#iG&cnH{(x&ZF;<H+FVapvU0V&A1") (eval% B "%wk9R4^N2$i41P[dx)IFKhQ:uKa_mDf@'bkq=WAU4UhWLTuIsk}]Va@EX") (eval% B "BYHObtj@worl2~7+{bcb3L'{TeRIs+;?'LGQgm") (eval% B "X{'.&0?%Zhp9?SU5ItO>Uv'Fc0xiah<7gVW`@rvp@Uw>d}*FDlx@g<=A")
  | 1, 16 => q1 (eval% B ".I7~~>l0.h(CG2QR3qwt;~h*$Lr@=qWP</5pQ1:") (eval% B "%qLAcL0abMksf>5Nqfrg5+KoMYx)NH>p2;HXg7dXCEEG$ah]RQHVrb%o%") (eval% B "C3K:[3YN0%wJ>xjX<yj$'Pu}J2#P3vkr$b>n*EL") (eval% B "<D8q(I)d43&E/ww`FX=#O|||1OE6IqkKJN=j7SWBHF}TV@1@~>s~NBMxY") (eval% B "$?>)}d:^iWl09%ur_=%1L_qM9W;)rL0bm_rFhnKm") (eval% B "$@i/8@%FPql5m[ZY=ttD%IttpdFm});v3.AGp&[o_}vwajScW{MF|A`?^x")
  | 1, 17 => q2 (eval% B "$6fkrR#Lllsej0VF]0|wxOu1>IFsZy$Ck[@YTj/Du") (eval% B "9OQj@nGx2i>Mv<.KzWJkega68wW5Pbjj7?)s#xP~6Cfr^$`+55=eVEc>.G") (eval% B "9E+m@qHz5u*^6b4p}ovWk_}_3/>iCQok5%y@2sz>#") (eval% B "4jdS4LO}P=NMtaBb@x6rMzLrn~EH#x/Ir(rw+pZlA") (eval% B ".KX]NnD*qB~fp|_Cy{9I/E;<y4X/Z/~bJK$3OK#<]~2t?miijMQG=h(9WAa")
  | 1, 18 => q2 (eval% B "&Cpj?F20jjm+_G4n%L2Hp(x#?_e(k''5ETT;$S$won") (eval% B "InIOn#1kcf{jT>T|%%_xBY'I{m^8_T;][ttCLa@*V5:Zid|Ke+<K;hj40s0") (eval% B "awvoK8c6{%$YAd76+a2$7F9Qb{ibCVJ6$_%U{StXf6") (eval% B "S~A=cn9w~I=MI4NU>*58TIpwsoWg)vdQ6[mi?TV;Wt") (eval% B "5{Dmf4(u.KxRWkj+]y8bx]}&%S~v'QjJ]>C+%=AOO`Ozj6#np(ml]OiH|NT)")
  | 1, 19 => q1 (eval% B "wu(C(8k?&RH)`AY8hHBNwP^ePo9e2:AOtlIdHRU2.f") (eval% B ")]$Vcz%?T+bJAQY]NEOImADl_Jt.TCQ(~s5*O0`sDpwta4AT{CP7t+#;f0r}") (eval% B "&N.AJ*(Xx&Ld.|uR4'R~C`k^Iv}r4rNQK4Z*wb(jD8;") (eval% B "[<y}.U7q1HWL%@Lw#~@Gj[T.cPZ){[<2Y@bc>)]Sy.1qM7onrm}C6C%+@PuJ") (eval% B "Ut{IT&VLG9>Z|0p.8&R9seh4{@iu{fxNb6s#]P[|np") (eval% B "/q}~]@LEobRc7<>kZZ<=i/v]C+f$Gx'^/N11;nSdl$ojP_3i|V~aL)#J<?XP")
  | 1, 20 => q2 (eval% B "=zr0(GAJ*q?3f6g77FJ&tmhJy<t_/b(@One@HFz6?gw(") (eval% B "$B}*$IZX@xd%5xF_&/^qPZ0lX%Ez4E.98p[S2DI_AdKt)6jK(5;'qErsYM{?s'") (eval% B "(TLAKzvr+7ibNg5PT}(4vnA4574A&6g]5P<aO6C>*fM?z") (eval% B "'L02e2c@^>]_0W1`Fc*zfJA|&6HdoLTeV;g0k1gAHwyot") (eval% B "[n/9_rb^s+X#lzQ=Kv5k*OKRR+4k)l;A1F/<2NtI8iv{r5STGP39f1Ih3s?FPq")
  | 1, 21 => q2 (eval% B "5dvy6U+MqY=UrX8K+:{z@CC15ZWR'SBH4*xF&/w9'./9:") (eval% B "ZO12^M*(V3s}[%/^HkUxYt?ey(movK2*wTQh#/Niv(O*k}i.B?w4sjUsXIC)]m") (eval% B "&sg%]2Pbtv7t?x=[noox~70Z)Q~ZQ8a3<+r4<8jGwj1%ej") (eval% B "&1Vq(bLnZSW+k$)|aL7QD#eY.YZ{w#n)%)a+UqFRZF^;Bz") (eval% B "=^IZ>#N;V_qxDt|u}P&U'E)@M<b+''X%_Vt[I'o:=tSGY:Jw?QHH@oXRgbgr'de")
  | 1, 22 => q1 (eval% B "$}u{L.<Wt05[9{P(X>n'0o[Lc.[Mcm92Dx&_Xy0_4[CLO#(") (eval% B "'AT#H&y7kxV|k}P:NY@0py<(0hAiTLEA/x@Yg[q>A<fD_~=&V*eSi2:yKrb@<`:W") (eval% B "CL=VJ*32<43E{V65#d*8~/hf.>KPVr^C:=uJ@T7R;z_KW9") (eval% B "$J01z/U`1;mxXKa&Op/AmWm_8R{[vDJ`DD=#7a~joD=aRER]=_DRzbYiz`[aQ)>Y") (eval% B "$Hb&vlsw:pbIh|0E(vL~|l(I}tI|&.ZM~1>J@5PkhdK[97)") (eval% B "**]ffYg<c>&^u4A6I3X]$r%8+Xn*Rj/=iiD$'E}s/iGCUoW.G8jXiH{ni?)CODKx")
  | 1, 23 => q1 (eval% B "$?nDyNs8}s=$rU>m?M{/MPw5/gR>PJn&?$u'FFU2ZA]~l'Sn") (eval% B "$yo04hjHLK.N#MAK_cR6AbJE@=mxDAcS^v~HdP_pFd`x9(amZ(NV$4zrQNN.;^4cO") (eval% B "(o'x12f?Nl2/=:*'UPxeo0j~^5ip~ms+v`brFqs.DQ&]>;ZW") (eval% B "4x19M2Qa9e=4pwJE/<i~_3p|w>J}tq)+_<CcDo0M@4K4_f@Z*vK/@NnqQ8Y;P4_N=") (eval% B "=(~x?^OzGp9T=%;YUg@_;vWiWoSi&RqubcFRD7+'PkLw|o3b") (eval% B "u[c2;iRB3VDu7X+mXBn}7p7tWK0yK8CP8@fLl._<Ss1t:[U}LS1XUD+:P+y<Jt9AD")
  | 1, 24 => q1 (eval% B "$Q]AD8T^YYQ{v+54y|/F(NL*3c9VS')~+eH(]6aFpC]&c9#Y") (eval% B "$V;v1ZIwi1b|73MUezmi;yy>q8qC>(2].xYw{Yf).3T1Fqg_=_jpn1it~|WbmQyh}") (eval% B "&O~Ap>/a_0g=4luA=<{%K;0'mS<d|zK}l?~@jO~Ti@AT)5q@") (eval% B ")Er+5(Ha?*R=13jC_R.HMaB~3eWli19:;vTsyx_}AaWsMu0&Kij_SYB1HPKdH);}e") (eval% B "9v+j$Q[<UaA=;qV_P0kK`&qCvq>e1]L]W4cRq|}Gn=D/h5FI*") (eval% B "Rm<4oPpOFW~UWP6NFTDX|Kc`~n1<lkxTre2=PTCyy3Fn$%}FdgC^`$>U36C?b6#>e&")
  | _, _ => (0, 0, 0)

/-- `chosen` as a Bool. -/
def chosenB (k : Fin 3) (i : Fin 28) : Bool :=
  (k.val == 0 && 8 ≤ i.val && i.val ≤ 26) || (k.val == 1 && 11 ≤ i.val && i.val ≤ 24)

theorem chosen_iff (k : Fin 3) (i : Fin 28) : _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i ↔ chosenB k i = true := by
  unfold _root_.Uniform2754.ChainDetailed.Product.Columns.chosen chosenB
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

def meanRate : Rates := fun k i =>
  Load.unitCap k * (if chosenB k i then (tgt33 k i).1 else ScalarCell.mLit k i)
def feeRate : Rates := fun k i =>
  Load.unitCap k * (if chosenB k i then (tgt33 k i).2.2 else ScalarCell.fLit k i)
def diagRate : Rates := fun k i =>
  Load.unitCap k * (if chosenB k i then 4 * (tgt33 k i).2.1 / 7
    else min (ScalarCell.mLit k i / 2) (ScalarCell.fLit k i))

theorem ratio_eq : Draw2754P.ratio point2752 = 5713/4002 := by
  unfold Draw2754P.ratio; rw [point2752_K]; norm_num

theorem meanSum : Draw2754P.ratio point2752 * tableCost meanRate ≤ 29625/10^6 := by
  rw [ratio_eq]; decide +kernel

theorem feeSum : Draw2754P.ratio point2752 * tableCost feeRate +
    (30980811/151000000000000 : ℚ) ≤ 9625/10^6 := by
  rw [ratio_eq]; decide +kernel

theorem diagSum : Draw2754P.ratio point2752 * tableCost diagRate ≤ 704628/10^8 := by
  rw [ratio_eq]; decide +kernel

variable (hT : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i →
  ScalarCell.TBounds k i (tgt33 k i).1 (tgt33 k i).2.1 (tgt33 k i).2.2)

theorem meanCol_eq : Columns.meanCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT) = meanRate := by
  funext k i
  unfold Columns.meanCol meanRate _root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3
  by_cases h : _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i
  · rw [dif_pos h, if_pos ((chosen_iff k i).mp h), CellDataC.toV_meanRoot, ScalarCell.threeLane_meanRoot]
  · rw [dif_neg h, if_neg (by rw [← chosen_iff]; exact h), CellDataC.toV_meanRoot,
      ScalarCell.scalarCell_meanRoot]

theorem feeCol_eq : Columns.feeCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT) = feeRate := by
  funext k i
  unfold Columns.feeCol feeRate _root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3
  by_cases h : _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i
  · rw [dif_pos h, if_pos ((chosen_iff k i).mp h), CellDataC.toV_feeRoot, ScalarCell.threeLane_feeRoot]
  · rw [dif_neg h, if_neg (by rw [← chosen_iff]; exact h), CellDataC.toV_feeRoot,
      ScalarCell.scalarCell_feeRoot]

theorem diag_le (k : Fin 3) (i : Fin 28) :
    Uniform2754.ChainDetailed.quoteDiagSV ∅ (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT) k i ≤ diagRate k i := by
  unfold Uniform2754.ChainDetailed.quoteDiagSV diagRate
  rw [dif_neg (Set.notMem_empty _)]
  refine mul_le_mul_of_nonneg_left ?_ (Load.capPos k)
  unfold _root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3
  by_cases h : _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i
  · rw [dif_pos h, if_pos ((chosen_iff k i).mp h), CellDataC.toV_diagRoot]
    exact ScalarCell.threeLane_diagRoot_le k i _ _ _ _
  · rw [dif_neg h, if_neg (by rw [← chosen_iff]; exact h), CellDataC.toV_diagRoot]
    exact le_min (ScalarCell.threeLane_diagRoot_le_mean k i _ _ _ _)
      (ScalarCell.threeLane_diagRoot_le_fee k i _ _ _ _)

theorem colMean : Draw2754P.ratio point2752 * tableCost (Columns.meanCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT)) ≤
    29625/10^6 := by
  rw [meanCol_eq]; exact meanSum

theorem colFee : Draw2754P.ratio point2752 * tableCost (Columns.feeCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT)) +
    (30980811/151000000000000 : ℚ) ≤ 9625/10^6 := by
  rw [feeCol_eq]; exact feeSum

theorem colDiag : Draw2754P.ratio point2752 *
    tableCost (Uniform2754.ChainDetailed.quoteDiagSV ∅ (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt33 hT)) ≤ 704628/10^8 :=
  (mul_le_mul_of_nonneg_left (tableMono (diag_le hT)) (by rw [ratio_eq]; norm_num)).trans diagSum

#print axioms meanSum
#print axioms feeSum
#print axioms diagSum
#print axioms colMean
#print axioms colFee
#print axioms colDiag
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.Targets


namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
open Draw2754P.FundedOffPoint

variable {Dm : Finset ShrincsGolf.Query}
    (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
    (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
    (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
    (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752)
    (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer)
    (Q : ℕ) (amount : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)



/-- **The 2,752 security statement on the 99 targets.** `security_2752_threeLane` at `tgt33` with
the three column sums proved (`Targets.colMean`, `colFee`, `colDiag`). Hypotheses: the local image
arguments (`Ut Us Ub Uo`, `ft fs fb fo`), the reader (`coin v adv amount`, `cmp` at n = gap = 0,
`top` in the form (6), `low`, `hi`), the 99 `TBounds` statements `hT`, `hM1` and `hH1`. -/
theorem security_2752_targets
    (ft : ∀ ρ sk t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut ρ sk) t x 3)
    (fs : ∀ ρ sk s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub ρ sk) b x 1)
    (fo : ∀ ρ sk p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo ρ sk) p x)
    (hT : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i →
      Reentry.ScalarCell.TBounds k i (Targets.tgt33 k i).1 (Targets.tgt33 k i).2.1 (Targets.tgt33 k i).2.2)
    (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (cmp : Comparison point2752
      (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo))
      coin v adv (fun _ _ => 0) Q amount (fun _ => 0))
    (top : actual ≤ ENNReal.ofReal (biasFactor:ℝ) *
      expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  security_2752_threeLane Ut Us Ub Uo coin v adv Q amount actual ft fs fb fo Targets.tgt33 hT hM1 hH1
    (Targets.colMean hT) (Targets.colFee hT) (Targets.colDiag hT) low hi cmp top

#print axioms security_2752_targets
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
