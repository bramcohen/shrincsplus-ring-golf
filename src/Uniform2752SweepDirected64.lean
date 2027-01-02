import ImageStreamCodec2752
import Uniform2752SweepDirected
import Uniform2752SweepCertGen

/-!
# Directed 8-bracket sweep certificate for width 64 (`k = 2`, `q = 46..73`)

Regenerate with `python3 -IB generators/sweep_directed_2752.py --width 64`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected64
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepCertGen
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepCertGen.FastLit
open _root_.Short2755.Primary.Grid.Join.CoverageSplit.Rare (fast fastEq)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 200000

private def packedStream : String := "004mi0RS(7009R!J3Ku;KR-Z_0096$fdBynK0ZD^NQeM0fdDQ7KtMr}00D&nH2_P9055?6E&@S8LXiLgg#a`FPKW?6fB-E9LPJDEL_|e}0096*hX4TvLqkJDLPAuC055<5ECfYHM@LAG0096;fdByjMu7kU09}XxF9}CTN=r;kO-)Tsh5!KoO@;sg224y$OG`^_hyX7JPEb)&Q&d%w009S7R8&+`Q&WS8051nuSzBCPUS403009SHUS3{ZU0t7o051SAfdByjH=qGY07-}dFM$C`gaJqZLxBMai2+K40Z9N%hyX8v04{+5DTo0+hX4VC0e%2ahyX8w0e1pLMMjMP0f+&F09A+pF9t(IMn_0UNs#~ng#ms5UWfoMfdO}b0dxRQjsO9M0fPZdZioOc2v1Q`R8>`0R#%At0RUEo00DvleE@`r051txT3lUTUtnNhVTS+#0APjy0fGU10HA^ZF90!t0096vg#k&30T7J=N&rfT055_8NrVANjsZ=B0>}VOhyX8y0>J=9jsO9N0fYchhyX7JK|(}DMn*@G00D&oe*jj9055?7cLYgFN=i$I0096>h5!MB0et{qhyX7DNr3@(0Z&ko00D&oegJQX051nnQdCt|S65h%00D&ofdN&8hyX7ESzCbtcLHHyVvPU+h5>>BU!j5kF90%u009I!K0iT1fCJo*00D;r&j3q^051VQK!O2CkN^RO0Z9N(hyX7DK!XCnkpKaO0>S`MhyX8u0e64`!ifUIhXg!?1Udj$hyX7DMS%f#0!vFwjQ|0L0fPcbNnwZpF9}LaO;1ozQBhG+g#ZBnQHB5kgaLd2aEJge22oR0R##YAkpKaO0et|5hyX7KT3udXVPaxqkN^RN0e%3Yf&ec7Gl2jB0Xsi~0+E>kN&rlV051SQf(2BF0+fgWN`wJP08fYjF91P;1%inMgNFjbgaW|;QiuRA07HQRcLGUCN{avigakW-1Udj&hyX7FMo3A41Urxb0fhm60ZL+s051niO;1o!Qc_ck00D#ngM$Hl0CI=`F9A|ifdO{{T3TC&00976h5!MB0et|6hyX7DTY&+01Y=}mWMzZ^0RUu&00D#nd;p|^051SEfdByjJb(d7jsx6`0Z9N&hyX7DL6HW_ivdaiP>298fC9mh1%rtK!T?l=055<9IRHt30>Y300fq!R09uFuF91h^1UiWYvWEvUgaLg3V~7AR08E1iDv$sHgaLp8QBiY<051nqR##bCTU%U=00Dymf`b8j0EvhIF9BR%fdO{{Wo2fG00D&ogo6Qm0HuNeF90=x0096zf(5UL2ttqrxByFt055?99*PF~j|H{>PKW?6fdd|l0oIKNF91=9056jPriueB09S|rFNOqXmjr46VTb@Pfd$@z1ZR*0XaG@z1?B*7hyX7DQ-K2Tk_2dm1?2#RhyX7FTwY(11Zac><$?!gg9YFKHh};E06l^TLW~GQi~&giOo#w40YXEO2KtHtN&ruY056mY>4^b^08)qmFN6eVj{pIO1?>P?hyX8v1ZRi}7>NXFg#ms5Vu%1Q08M}b@RkH<g8_X2afkpf091kn-hc#Kh6H4d1ZM$QhKK+!09}CrcLHN$WR3s<hXH?s1>gWTfdByjK8FEGl>}=6MNNnRFO>^207!=cNdQoY055?8!IKH;h62F=REPjC07ilbDTW6si3Dkd1?m7=hyX7FNlHwO3K@$Fnt%johyX8w1ZR;1XomrS0CI=`F9KCpSb+p+jRa(g1ZV(<hyX8x1>XQ=kpKaO0e%3Zf&ec7IDr5G0Y5{82t$|*eE?60055|9NrnddkpW5oQiuRA07Z-m>WBivg#y9=RfqsD0Y^xI1UQNZDvJoE0!m6-hyX7DN`VR(jtUuy3zYz5hyX7DPlXK#f(wC>4F~~KbBF*h09JtkcLH2oU5fw#gazh<0|5YuhyX7EUtxm<-T-HX00D>v=Y$7lg9lguIe`EH06>8Y1d0elj{!*lP>29807ZcW36u*mgaJtaQ-}aB07iieV2cUqjRL{|R)_#EfehM!4o{2#0g4Eu09=RwF91t|3y%O%j{pIO0e}EyhyX7DP=En<iwy_>R*MY>0#sCVhyX8u2UY-FfDVF>00D&ofC5`viiiL&2Vi1kWoBn*Xo&y;h5>|w2V;W=SO7YK0096&f&<%(2t$kllK@eO056gYGK&ax091$oFM<i_j|u9B0>T1HN>_*gF9AwRf&#*s4pIPJhyX8v2PlCDCW!^BiV7D3P*7%w055_8ca04Qg${{>0|EebhyX7ESz3b+_=FB}j1TyN0{j4rhyX7KVq;}yXJ}|?i~s?H0fB=8{{W|g051SLfdByjLV*YrkO&ir0Z9N-hyX8@3o?iV3jkG!051VaN{I>Thyuii0>S`ThyX7EOH7Lb!jBG70Zv|s051VfPmTq$h6|U32(AEUhyX8x2%(e+pMwJa0CtD~F92GB4uO;p_k<C20E~zLFM<Jg0cmQF00D&oe*$M`sDc1506c*J0RlrvNs0s9kqmqQQ-}aBgaJvA3o(WTjR01N051VbON<4BhXTWe2!Q}uhyX7DOn?Y;fC9pa00E5-QUG6w051Sffdo2@61s#7lY|E<0BDE+F91}42P%RHppFQkgbsuPS66t5056db_=OR9gaZHojfem*2xMkwX=-X~Yixr60RU@<00D#neFA7`se%A606l>K0RcrxfCin51Kf=adjU*ThyX7EN=t+RNRI(ag$c_5SBL;F0ZUAV0>F*}#e@RF09uFuF9A(XkPcA*Q;GyS0APp!FN6iL09J_wtcC|Pg9j=AX@~$Xgb1OR2%iF2Sb2y5FM<n^j}Q2W3y=X|j)(v+2W4kzYHMt4ZHE8>0BnT-0fYg40com&055?R;{iTIj0NA31?d1$hyX8!462t5t^ibs056FJ-;@RB09S|rFOC#2j|w9IU5EfLfCb-z4F-k<+K&S&0A`2)FMtK#ffQYc1=@}jYXEhK051Sqj}_RB2VVe+hyX7DV}J<Ega=lY2V8>(Sb`T|0Yyol0Z9N-hyX7DN}mBq09A+pF91u52%wS(sQ_4r051SdgA_1?1>KSgApl;8051Sgfd$`(1>lhl5dde1051VmR*ePVjt61@c8CBkf(KRrV2l6(ivfiIi--U(g9lcI1>uMXTZRFG0H%TfFM=5C0Y*xR4fB%%lK@kQ051SbiV+f$0Z9N>hyX7EOihXf-;n~s09l9tFM$h=i4Vw-1fc+5hyX7EQBsTr;ExRt0BDE+FM<#E09uLw0gVBL0C$K0FM|hGg9YJ;7gUJ>g8+<(051Y&WMzT}ScnDJi~)oIXoCpQf)(TdM}Pv6iVgFS0Z9N<hyX8u1PO`-;E(}H09S|rFMtf#iv{410>J=UhyX8v1UQQnFpdN|0APp!FM<sR09J|s0gVS@0BMK-FNG9dfD3w+6l4H+hyX8)5pa<QT>y=U051Y(WnqCB-T-8P0eyrAUXB5Rg9liG67&E_j}7yV0+Rq$hyX8y3Fw&tN&r}h055?Bf{O^Cjsn5}TZjNJkPpd?1Udj=hyX8z4F`$^t&0JL0BVQ;FM<w$h7N&;2VaN*f&h7l051YxURi<_+lCQzj}q(vj)(v+188SrVS@yS0$ycjg#mku2;GARSb`Gt07;My^Nj&X09J?qFNX%pmJ`+hS%?5Hgck9M0YQxbIsjaV055?L$&U}niUc|UVu%1QgAE6c1+9q(DgbMU055<Du!0ZxhX)yq0fPctTY889F9Kj+T7UpDgcnwe7gB`-0|1YR051b+Xk%i88dw5fW@v#3+l~m@0IPxkFM<_@0ZUGa7z~mNHUUsqhyX8(45|QAkpMUVT8IEIgBJ0L0YQ!dg8*HK055|I7>*pxi3B<TV~7AR09AkvV}cc`jRmfU2Pyz;hyX7IT3J<7Qdo%yr;GuD0$f~shyX7GVPITZgc@4`USNX(e2f^=0b`Je051Y+X=Q*KS%eK=3TJ6+Y;A6CZf|dHf&c-73SI!Lf&edq8-4;zP*H*y44DB+09c3sF9cCfPf}Be0ZWhoH~?FS051YkP*H#a!iNQgkO6`KUWfoM15{E@QiBQYi~_rd1UUd?hyX7FS5;Af9Ttfi7mNom0$5mWhyX7GTv}FCg9NRD9)ynyAp%`pe24%q17l%bTZIi%f)e$Q7|;NchyX7GY-(m?ha1xZXlH4G0eJv#f&c-90e%3jf&edr9zO$4O-W9Q0+o*eNdQ@h051biPD)RT2G5TGHvn9S051ekPfJQrgCCcR0>g&_!2n-~051hnQB6!tQHcaUj1flyR#s(*051krR8UV(PE>#Z7J>&chy|>M2Pyz=hyX8u0`P?u^nxCRj|v|FUVVrFFMtB@gaAneSy^CTVPudLYygvp055<7@QD{}2We<(ZEkOGaD)H>f&qa5u7UtBgBAUN68Hg5O@jeTi~&l90Z9N_hyX8u5w8MIPEddZAc77li2+K60Z9N|hyX8v4SE7lPf>s(Y=#2HjRL{|V2A)Ofg76$Qc+G*R#Z?_SAhk)j|4gZW{3bUg9#A?Ra8+{Re>9mksFQxZ-@Xd09A$n(E?dkRe}%(jS3zCUw()HF92ML81DjMU}Aw3Zj22M0F;OTF92nW2Yd=+YH4e3Y;A9FaB+bE0fGU50Iz}oFM}A5f)_&qPfkmL0ZfAe$BqJ%09%LvFMt6_f&oi_0+y2jN&;0?UWfoMgAT(3QBX}xfF34-6byz1eT4$S0AYv#FNG5?15;8@RE8Pti3B<VSXgI>0569X@PGk%0a{yv7b}GYt%L_E0C0!^F924E3*-V@T3mqvcZ~`h0Dy=9F92PN80!LJVPk;~kBbcq0F{UUF92qZ9?b}AYG-V2Z*XyPfdB!50et|lf&edr5Cw)A$pKJLhXG5A0Z9N{hyX8z7=HswQBYEW1P_7)5Q_mx0AGjzFNYMU0#Z>^h#?k;05t$&hyX7DPlyaP0aI0pAI*jVe*kER051SihYe2yS5{M4h!-!00e%2+hyX7DSBe<$09=F-eu)Gf0b+rO051SuiwbW8V`5)qffRCy4v+wrhyX8x80d)_a0F~?XlHGK0eOW00RXXr055|O1%&}gg8@s6BdLS|NdR4l0560ANreGQkOT|?S73+$F91%64)y_3RE87}i2}j^V~7AR08oez1_D)7R)G@6jRZOXX@~$X08@z$)dE;oS%C<tj1f!#bBF*h09cC?Kmc8Z3L=OEA^?Jj051SviwbQ8U1VcmWoLj835X300GEgWFM}B6iXcu1W^HU~Zg6pObA$i^0I~"

def allRows : List (List SweepParams) :=
  eval% buildAllParams 2 46 28 (Alias29.Streams.decode packedStream (List.replicate 224 47))

def rowParams (idx : ℕ) : List SweepParams :=
  allRows.getD idx []

private def fastCharge (q : ℕ) : ℚ :=
  let u := MiddleBand.width (2 : Fin 3)
  (fast q 30 : ℚ) / u^30 + (fast q 16 : ℚ) / (16*u)^16 +
    10 * fast q 13 / (2048 : ℚ)^13 + 11 * fast q 15 / (1024 : ℚ)^15

private theorem charge_eq (q : ℕ) :
    MiddleBand.sweepCharge (2 : Fin 3) q = fastCharge q := by
  unfold MiddleBand.sweepCharge fastCharge
  simp_rw [fastEq]

private theorem directed_ok : ∀ i : Fin 28,
    let r := checkRowBrackets (2 : Fin 3) (46 + i.val) (rowParams i.val)
    r.1 = true ∧ W (2 : Fin 3) (46 + i.val) * (fastCharge (46 + i.val) +
      (r.2 : ℚ) / ((2^200 * 64^(46 + i.val) : ℕ) : ℚ)) ≤
      (sweepTicks (2 : Fin 3) (46 + i.val) : ℚ) := by
  decide +kernel

theorem row_checked (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut (2 : Fin 3)) :
    let r := checkRowBrackets (2 : Fin 3) q (rowParams (q - 46))
    r.1 = true ∧ W (2 : Fin 3) q * (MiddleBand.sweepCharge (2 : Fin 3) q +
      (r.2 : ℚ) / ((2^200 * (16 * 2^(2 : Fin 3).val)^q : ℕ) : ℚ)) ≤
      (sweepTicks (2 : Fin 3) q : ℚ) := by
  have cut : edgeCut (2 : Fin 3) = 74 := by decide +kernel
  let i : Fin 28 := ⟨q - 46, by omega⟩
  have eq : 46 + i.val = q := Nat.add_sub_of_le lo
  have h := directed_ok i
  rw [charge_eq]
  simpa only [eq, i] using h

#print axioms row_checked
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected64
