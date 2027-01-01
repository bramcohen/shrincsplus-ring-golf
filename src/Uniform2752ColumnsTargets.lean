import ImageStreamCodec2752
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
def tgt33A : Array ℕ :=
  let lens := _root_.Alias29.Streams.decode "2oxg}6cr>D6&5H12qhL47bO=L7$z_S7a1oR85t-U85$@W85=1Y8XGAa8yqSe94G?=9V;CjC<6-~EFLQ!A1ogqEFdi;0R|c=8!8(dD<lB{9V{pTBpwJY9v>|qE*~x+C;=BQAuk~?AtEp$F(M){BQYW|Br+s3BqcK>0Rbj7C;<Z}G$%DA0VD+hC^i" (List.replicate 156 1)
  (_root_.Alias29.Streams.decode "6rG{)ndKF;KUe~-7|}K+=}iBX;{cuj0RVt7HVv^8_G#fW0(t`L%O=$}EE6A<l%%5T{S@{y4uK}5pCotsn?8-VJESDEX}|YR==ZDxidnEYp8#M101zxV4>$d@kItZ77iG=AaGGd84=fZP_oN#;`zzlq#z;J4@7I0`1uKV#FM85ed4#@pZukJ=1?sVfU9bV50Av6_EIAKcO@o@ImijMD<{1xe!@__p6dwWS)nkp{7xc=HVmuH#1Y2Ru&QFH~R;Gke&wukw8TJK7SnsEQ#-IRX0RRvzIuJme`|YQX>dyW8cP`iAfv7+%6(6QF1qnc&wEg@XC-tV~bHgrQo0dM^rAV)h+j8P-+9e0r>&@!c<^~I)0B8V!C_56R=0+Vlawys^a!{LK+TCg-<O3)cAJyjwsZvGb-Raq3trT)<a3bFV72UIJ>@45Kv>uC_s|ucgFZmItfvd1#0-*qF0RRvvJraZ{^=MlXGn89!nBq`5)%g>q=O`8*EF7Qgbf&q4-7lkYaaP6|jx4TOZkO~SS(7!Rp%PQr3B{xN=CwelQ?LP}0BisVBs~)*FZei~k$%1J<Ez?8!o2LEOwQ0G79R+TN*!a_r<D2cau+Kad&|D5u%CnXUUf1q!o&2umLLpBi|8ree=gUqkdsaWq5y3H00<;M6*Z?vr7%~Eso9KYhVW~IYT+NaHf{kZ7$2s>&5!ACu$aqUoJ$9zM(He$e;fgsA-x=1mWrdEfRhbHJ+;FAjDhRTku|&es-pmM001aJ74$wdx<2ncgx%17_H_Fq@mb!h_gYRQ7$1d9m25Q?T=0Vf-;SeV@yc^GGIGQ{4{Pd!99gVIbutdD=i&3nHOv1}6yu?5)E=V&Qyc&Q0uO6C<lG(N6MIciF}({Z0DnvyhPi@UwFUtsTOVBsB)?k{kH5>Zb9LxwXBxbh)+7YdIZ7*`O=pPfEFllXFFD7&_}o5MIk8d8ycejU18gh+9|1W^zY)*c0e|>QTNEf=UanQ|<PBidBGVMuIZCfyEg!u&wUasv4y1v^FT%IhA-l9E<`S>ru=+?Z?bWI&hbs>}X$#1%pVDVN4%z?t#To^r0C*n);joTJ+%pjZiD9v2yC5BoIm6UjpwiQUN4o;y@T2x0XAQixe`KetQ8nI5q%_+9IouwE`8@(}3VrvZdo{c05l9C%qW1MCtw**q%Xv2s+8pAf0#76W9|3O~f?di>XbIRap6X%72=%^E`y5yJ_WdxzEdp=qLLa#J5mrWI4CPBkcFqKPK_JiSh1L8utj_^`aarL<;@A{a&(Q)VP6>%^B7Sf-KgV3o-}`)BrT~5)5PgZB?I3ANY(@ILmiPM%?}3!-R!G9y3yV$UHhrPCAJZgtZ9eZu85E4n@K_7p6Ga^Jh|T8{G%gtc#;(TxBNYLCQQOznRlP6ajH#kHllr{&(f+gurT~8?+#h_bqXe9Np3_#%GBch4VGym)m7(X#8Du`tRt1@E3+o@GvI0vkh%ON^7F5To>{-4z=LB~PCw+_r7b~k5UJ%3;3LCO=Zgg&;)R)OTmQIJr>ew<e-p!`~f*%l999V!{84&$tszA1is@gJHYS=B9K*CN<k5aCK7YZLRWmH#xt#%p1So_j(RYmOV(i?Od_ajKuig7D2i+W-hNLZ3+SD>g$hj=Nqld}Rhc3ju{w{o=L5~l!z9{>TfTtk;$0ur1&e;O`Y_V^e2Pm#7V0#4|V5Lekn2B!c?AAp-=Av%<6D!IM&+^<-~S%0PVm6v*oVmrG4f=74-yBtE+;^eRO%Vxod3&UOs98)<(0W9=VLX*emcL{N)0<<3h03cO|k8t)>36DMQ=m(3LumthJJ^3NlSw*|3z9H=&Ujl!;TQNYo=`L?b`z{Xu$HW{)9>2zTtD+L_#6Tr500gK2Y9Bx^4eYZGOI(7Uh2deNb|gK)$WPxCY{gIA!Z?vx(*CIcOdkLsS<?1F(WyPFKpW3tuDEZT(4<Ezh7wf>ET^ctHg5pQrUa@e03Q&o{`qTDVqIuV>Ur~+eQBs{;dW1Mb<bgC*xqw0nJ*dxf6xtM#r)|9O5H(KGaf17>8rdFqu=pm;>V%@U><;cfl9OW4^oiG3m#q#OEnfKg_%%Kabo^e-Jpc~Dx&~I1G2EGJ19gS5ZhWUn~!P*6#%drVUab1#?If`O&K1yY{T{JIT;&g5r-^wO$1NTiSxaIynv21^@p3J1I8a9N~zHSPiahCYpD?RD2_97ApMaN`vsniS6L?;1Q@XZXQTi}1K%8!N+?Dj8$TnY5jC?DH)MjLi(#6SHZ~Z^{T?ey6|wSgMpmc86s0-Bw-`Kmh8)RQW=<^ej=U)pI|-uzWFG)j&Iuy{U0mK4G70uR{vV4M>O2@x3PdLJel4&V*l+?Lt$3sWNgs3zlAJDi62><d87suvUG5|PJ{iPugf7uZ9VG(W=Me#!5u^Y~ALN^ZQVE-EayA-%G}aNZ$0!vqED_QgSD_{8X;DQ%paGWdr2>;5fXX>xB-3P5*oK@ngE8nA59}#vsDmCTouACsA;(p?0?acTr2t9<Zb6dM1tdxz7{h+hb|<@5U+|-A@Q9{_X1lx9__h2?_AL}M*uiTi7%s&S9=hR!<P&lA5^{Q?GhlXhcw(5w>f@yWkRJfhnAERvE1(O)OU?H{z4r~t6X7+qU*h>iwex;FAtwaxP6Pv$r2tGHP<ad~H4<-zHBBjswls0=+w}lVZhv_o8ooBxFtQ|Y1UJeObrz)nO&<{DXgj0>)hIFu7z?O`O3EK>)uSe&3B)VFp=4I2%Ay44-2ZKRr3p?S0D#~(dBYJowSj^vi9Hd0aX&P9P|9r$5yY1f$JG0)24Wms)Nb_$rT|VK%40~WksXStR<3J7_XAUFH@FbGxsR+v#WOxpWVo=$1PUZJYaXTmP9OC0X-?Pz$0c?5beF|fK;Zk=KTkN|>}6rs>BT=m3bF;Shl=cE%BBI+9{@nH3$JJ_-wb223kplO9o$go!m_wUG67k7-*-Ul83zpr4}KFuJEo@qP#<I82*ex*-wcDaie!mJ98F|X(oB4N%k7nv0Njg4=p-Kv@q`(E#DISW-|eUnc&50fMAGt!to`+WzI{{i{sC79E%{WBFj}jBrvSqr0LV^fZNVE?3f8Mo((I?YrYcFcXjTz^T+&Z=ta!cB2LS~Z5FBW<6Qv8oBmf@>o{NS0aRgTiK0%(4iK$S?7=^+=&>uRH8tO6vV!%irL5dEmx)0-Fg{e0H1*9nTXRi(jP_0G?;3`~jw1p0G3VjR63*h3zVLfi>rvP;yfb4YE7Q6wS`|^{^PJ*c3VL1<;pdU(;i7I-^Vm{V-2>amA2>=Tqg=(k=`yYVDz7dEy4!M|C-Rce`fSE5ygHX#}|JMHhCQ4L<Zw&|rT$?fz@w~!{r~p$kf*)ldo2h1iTl8Giz7?$>z8>CX<VbHu2e_J|{@eyVYheOYfRCsOS|0!)##+3N*9t8FvO|{qY#3DX#SZ)W!C5QndB)ATWO56yUW(sqSx^+L2=J(>09GHni7MQMya6pRblo19IckcC`$7Y5NCq4^Mae5*<tT(7+oNWu7Z-WbSdEACt4)E7mvZ_BYfIP}80yIYH}GI-4sNRewG8j9G;xf>z0Dc^st9r)^)7BruCW2@d-q=%G815Fh8_A|P;vT`57A!YhBm!H3uW>f@Oz3=#Nl@xDX9QhA3cSoX6kfB>qCFla;Ba{1%gNq!qEo^AB@zYN%yprNFTr1-r1=Dw>o8}S0RsnX=vO<hLU~kaX?1SqrtwAeKrsw_*$L>QK+0;=+-dE;eowXrUc9=03U#4b(6s}JOmS35zH&c-OCtXtQH+>@;nk_X4(sJmFNulJfJmjvksEJgUujAssS(`fMTJ$NuFZ?|J%V)9=0C?N<=%3;$>~il;T#}&FXJz4E`U$OI?o<Cm2vlWh<r*E+_yWfb1r!a2N6h&D%ra|Kt5MSMfjSFd1Y7kqLzhbq*Zw4Y9BzVN>a2vXg>1d}6Dr0JR?gv{wp07HFwqa^O1}<+}(3tG5wZT_L3^L@*R@$!u;7fb&y3)V-nC-64r~$9Jj$Y99c^Xzm11B5eg-=N+-smhTMPSo!c<^kj|GKgb|`v)v8`+(mp<=(`2yw|mhsp5UeiL@WRw)C;H>kgFjZlf=uuG=EFG?-vadl<0#C0^NNR7l;uY4J1=KcB_JfjY8i^fg0_r0TUmPtZp)RhKJpq*?Mw2bQ%64Z^G{NBrFjFP7$f_r96oYJ0_iRR>WXuVZ8bFcd85$9{}hnEHzW7D*|irYO2T|T&!)lAYjr^u^Ct#uk|UY#t)oSK4~+UF=$}*15$!~Y*MHOMJNC{Z~" lens).toArray

private abbrev q (n d : ℕ) : ℚ := (n : ℚ) / (d : ℚ)

noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-- The 99 exact targets `(m, H₂, f)` (q = i+1; k = 0 is u = 16, k = 1 is u = 32). -/
def tgt33 (k : Fin 3) (i : Fin 28) : ℚ × ℚ × ℚ :=
  match k.val, i.val with
  | 0, 8 => let d := eval% tgt33A[1]!; (q (eval% tgt33A[0]!) d, q (eval% tgt33A[2]!) d, q (eval% tgt33A[3]!) d)
  | 0, 9 => let d := eval% tgt33A[5]!; (q (eval% tgt33A[4]!) d, q (eval% tgt33A[6]!) d, q (eval% tgt33A[7]!) d)
  | 0, 10 => let d := eval% tgt33A[9]!; (q (eval% tgt33A[8]!) d, q (eval% tgt33A[10]!) d, q (eval% tgt33A[11]!) d)
  | 0, 11 => let d := eval% tgt33A[13]!; (q (eval% tgt33A[12]!) d, q (eval% tgt33A[14]!) d, q (eval% tgt33A[15]!) d)
  | 0, 12 => let d := eval% tgt33A[17]!; (q (eval% tgt33A[16]!) d, q (eval% tgt33A[18]!) d, q (eval% tgt33A[19]!) d)
  | 0, 13 => let d := eval% tgt33A[21]!; (q (eval% tgt33A[20]!) d, q (eval% tgt33A[22]!) d, q (eval% tgt33A[23]!) d)
  | 0, 14 => let d := eval% tgt33A[25]!; (q (eval% tgt33A[24]!) d, q (eval% tgt33A[26]!) d, q (eval% tgt33A[27]!) d)
  | 0, 15 => let d := eval% tgt33A[29]!; (q (eval% tgt33A[28]!) d, q (eval% tgt33A[30]!) d, q (eval% tgt33A[31]!) d)
  | 0, 16 => let d := eval% tgt33A[33]!; (q (eval% tgt33A[32]!) d, q (eval% tgt33A[34]!) d, q (eval% tgt33A[35]!) d)
  | 0, 17 => let d := eval% tgt33A[37]!; (q (eval% tgt33A[36]!) d, q (eval% tgt33A[38]!) d, q (eval% tgt33A[39]!) d)
  | 0, 18 => let d := eval% tgt33A[41]!; (q (eval% tgt33A[40]!) d, q (eval% tgt33A[42]!) d, q (eval% tgt33A[43]!) d)
  | 0, 19 => let d := eval% tgt33A[45]!; (q (eval% tgt33A[44]!) d, q (eval% tgt33A[46]!) d, q (eval% tgt33A[47]!) d)
  | 0, 20 => let d := eval% tgt33A[49]!; (q (eval% tgt33A[48]!) d, q (eval% tgt33A[50]!) d, q (eval% tgt33A[51]!) d)
  | 0, 21 => let d := eval% tgt33A[53]!; (q (eval% tgt33A[52]!) d, q (eval% tgt33A[54]!) d, q (eval% tgt33A[55]!) d)
  | 0, 22 => let d := eval% tgt33A[57]!; (q (eval% tgt33A[56]!) d, q (eval% tgt33A[58]!) d, q (eval% tgt33A[59]!) d)
  | 0, 23 => let d := eval% tgt33A[61]!; (q (eval% tgt33A[60]!) d, q (eval% tgt33A[62]!) d, q (eval% tgt33A[63]!) d)
  | 0, 24 => let d := eval% tgt33A[67]!; (q (eval% tgt33A[64]!) (eval% tgt33A[65]!), q (eval% tgt33A[66]!) d, q (eval% tgt33A[68]!) d)
  | 0, 25 => (q (eval% tgt33A[69]!) (eval% tgt33A[70]!), q (eval% tgt33A[71]!) (eval% tgt33A[70]!), q (eval% tgt33A[72]!) (eval% tgt33A[73]!))
  | 0, 26 => (q (eval% tgt33A[74]!) (eval% tgt33A[75]!), q (eval% tgt33A[76]!) (eval% tgt33A[77]!), q (eval% tgt33A[78]!) (eval% tgt33A[75]!))
  | 1, 11 => let d := eval% tgt33A[82]!; (q (eval% tgt33A[79]!) (eval% tgt33A[80]!), q (eval% tgt33A[81]!) d, q (eval% tgt33A[83]!) d)
  | 1, 12 => let d := eval% tgt33A[87]!; (q (eval% tgt33A[84]!) (eval% tgt33A[85]!), q (eval% tgt33A[86]!) d, q (eval% tgt33A[88]!) d)
  | 1, 13 => (q (eval% tgt33A[89]!) (eval% tgt33A[90]!), q (eval% tgt33A[91]!) (eval% tgt33A[92]!), q (eval% tgt33A[93]!) (eval% tgt33A[94]!))
  | 1, 14 => let d := eval% tgt33A[98]!; (q (eval% tgt33A[95]!) (eval% tgt33A[96]!), q (eval% tgt33A[97]!) d, q (eval% tgt33A[99]!) d)
  | 1, 15 => (q (eval% tgt33A[100]!) (eval% tgt33A[101]!), q (eval% tgt33A[102]!) (eval% tgt33A[103]!), q (eval% tgt33A[104]!) (eval% tgt33A[105]!))
  | 1, 16 => (q (eval% tgt33A[106]!) (eval% tgt33A[107]!), q (eval% tgt33A[108]!) (eval% tgt33A[109]!), q (eval% tgt33A[110]!) (eval% tgt33A[111]!))
  | 1, 17 => let d := eval% tgt33A[115]!; (q (eval% tgt33A[112]!) (eval% tgt33A[113]!), q (eval% tgt33A[114]!) d, q (eval% tgt33A[116]!) d)
  | 1, 18 => let d := eval% tgt33A[120]!; (q (eval% tgt33A[117]!) (eval% tgt33A[118]!), q (eval% tgt33A[119]!) d, q (eval% tgt33A[121]!) d)
  | 1, 19 => (q (eval% tgt33A[122]!) (eval% tgt33A[123]!), q (eval% tgt33A[124]!) (eval% tgt33A[125]!), q (eval% tgt33A[126]!) (eval% tgt33A[127]!))
  | 1, 20 => let d := eval% tgt33A[131]!; (q (eval% tgt33A[128]!) (eval% tgt33A[129]!), q (eval% tgt33A[130]!) d, q (eval% tgt33A[132]!) d)
  | 1, 21 => let d := eval% tgt33A[136]!; (q (eval% tgt33A[133]!) (eval% tgt33A[134]!), q (eval% tgt33A[135]!) d, q (eval% tgt33A[137]!) d)
  | 1, 22 => (q (eval% tgt33A[138]!) (eval% tgt33A[139]!), q (eval% tgt33A[140]!) (eval% tgt33A[141]!), q (eval% tgt33A[142]!) (eval% tgt33A[143]!))
  | 1, 23 => (q (eval% tgt33A[144]!) (eval% tgt33A[145]!), q (eval% tgt33A[146]!) (eval% tgt33A[147]!), q (eval% tgt33A[148]!) (eval% tgt33A[149]!))
  | 1, 24 => (q (eval% tgt33A[150]!) (eval% tgt33A[151]!), q (eval% tgt33A[152]!) (eval% tgt33A[153]!), q (eval% tgt33A[154]!) (eval% tgt33A[155]!))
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
