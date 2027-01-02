import Mathlib.Tactic.Eval
import Alias29PortPairEval

namespace ShrinkPairRows2752

private def B (s : String) : Nat :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0
open ShrincsGolfCandidate.Match.Pair
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 100000

def inverse45 : Nat := (eval% B "$k`SOHAt76w}C=tQm3kXe'rP0Zh1p/rB}2E;oNtnj@r0_(j.;`_('v;nU>bZVj@%egx~s`Wu2TNbTRHR/kTwQG98HW2bfiD't%zz3yK{*n#0amaJjNNhL7S4Y@D=([~J{vo&UMsDyDD0g(j_Bi>$Wn|LwY`.bE{'G%c6SLhU]X(7aI`=KNS*?r*O<~<]Ld_VEq}R?'yDA#mJKfMw3[?iQGzwQ5DMA*_ULS(NYY99q%V[MI%g4*KnAGIIRM(1_jj%O~95+4bHfi.T@]%K~@|ml4~#H};UhCW8ZKibm=VLo?84[#e?qouGs|tssb6*&)M5wJ7u+d?hC=UVMhXBLPbb#3&JlRdZkHm.$#Z/sIOEAql#RGIDe$gJ8hO_U6j`/0|TOdI<'jBNa9tqO]^Yr[n|~okO'5fE8Kxe=$l({)XB^QQJL[=^G|O196*RmiE[p`%5*v0iY$HdziJq.<RW6os~<'Or7>/<V]QM[O5b{r#(Q$#$$nx}J+Yoy]2/8:&DJ8oyY#tuy=qha]}>{M*ze%htwEy#A6O(Y4V{2;J$$%N7?~y#`T{aB?txZ%ykm28bxO0cdhP/jshBD/NeB7_kTQ8sX'>{%S~jF[)xU@JpN/'[*n2ofEw^g(gp5h^n'A?Rm}z.E{Qp)ebWp;f:(efX[@Gj~9Hiv+r<jcS./2eb~?*Mkxba1YL?NN.'s1Kz2O}bSulAoMFlypt]U(GHV>8zGTJ>3ge.Y7h&;<3&u|XZmNku~B40Lcc@N2w{lGZIu5VIIlz/%E'MnH{cJR?'/#E6@B|&=BcEk'M8Jzbn#sXQ62D#:J`$B)]3vT:p0uKL6G4R;YYm|Vl(V.Mf_cf21X.QqU5tcFR}Mt3/q${TQ'`OOhBc:9%.%aUC=@j5E}4P)rX+Q5?]pD[z@T^]2Z/f}|2t%+#wstbw#0u<_h+624)t$c.?^1ncahkdxiVEp|.NNzSyBN6+XK1PWT@@YYnrTq=SAXAo_Y'azZfX:8%TtckfXmR$49F.LHW@}R9aD'8]guyp&gPjNt+C^OZ=L^w;rFp`Uk{#[*g`rMJzw}=`pk]XG0HMlWjuI3W7`]2{S]9<kLzEKp?+}Rm^BJw??'?HU'aT+e`yG}#xY?'#()+cc=d7$uK+3A/qMW?zv^&))Guv/uR1:(6lsf@#|8Tj%.Dj}kZ>[`77R5smCb.833S*:8(CtksBC^AqJCy3a>6Nd(uh?dbN<d;Jvb_OW]m0]Ns;^M4}3YS)%RoAD.nI@]+#cIAD>v:~X`m[%EPNEH{NT$GGMME:)<icm%G:0A]AneP1irDYa]Tt0wWuNZ7eTMV376[7F{X<g9uj}EzBMRzJwx|NZq%F{o)Mgflz`99K&aXiN&Qwi/&T.8DK7f|G`:(R912'WY5@m#2AQ:Kbc:c%cEmL4D_NZe|7)/x2OetGUB+fjH@e<VI]x=xEK=dQ_rtu^%40w'[uQrmQE_D&dW`D?fu|]4b[{Zq2CjLpLqo0S_S3&{v]iceLZ?*HqgGm+eX}|XFLl;/hbw7}hC@+8$O#Q.mL(iezRHr6XP%jJvO<DW2U2^p(X+q];s>'Tjn?^2[/`wm*}w0lES1bciR;$=NDi2;Q}Jj7)pQTh}>DQgI>k$(Z461UooU?d%J7EHerq;i4B*Z:y7M=3O~5TO'pX6vYrT)*J7GN7YWdvR]zZ}[cN7&^JCdf3sb(iZUVrQyWU*:V'Q.g%q_i>WjJ3dVAb/&ZRLI]U3>a<))WI8EIM}u@5`hkLFMlcUndKfx0ONh7j00oC=[K3=e:'x/W)GN?F}8R:*63['Zrl6.ls+d2Uo#5T=vd1qZzb=[#HW[B)FdNOR'&M(|#+jMT'jju%(=_$$ctnBoDU<KJF7eHGLX'I'vHx;5EfC%F`f_o4:Uk&p0]R;eECR$U}UMXNSk'rOWl{/M0u4?&yh;gLHi0T`/m#E{)t)ptkPfxeRid/_(D[7pqc[SxUghHcm.?]D+XM27cZ{zL}cqT3#f([sp.uk~lQ3BH.4cX@:2tJ`s*EpaAK&:B9|hX?K`TU0_SOWk[1YFT7*cCAR8rg:}zDa]I_pA^x?XCqK_3;{w+ZPWU`8xw$2I89mP51ehgWPGN%3Y.7ZEvYTSI@q(]8U8=0315Z7Er(y~Xq]N7n~ux:u<V1ZO.xZ%3WhYVeUEvim['~|iR9/raVE0gz~0akx@w=L4=Ei2zWMaI|6.c`wV2eL*C:=9(?$<h'2{^(WA}51hN=zy^A7aETA8%[Q.C7pi:$cwzd?l'<Oi>4&t={zv9qyJN(>>%DF&##dI]PV[l+3c}KTe)Q]?BV~KNj2]X^Ms=pj[]ScKPwDb;RML|(W|y')K?$R1HB~Hm&f<Xg@o]Fa;LV3l<9+WOXsPPICH7qC:0Zg+MGC*faM}XELM<xxO$<+p=]8gmdwf'7)G#FdvMhbp`^Zz#X{DDd(N11=Pyl.}(bcWdcN>.1h^X$g3Q'`>ohD0bnI)GZZIbx4h)r;5CnNQrcnAuddTRgtG9EkI~G.GtgTJrlY0mpKCuFNpb9Ww'qt{?hqQv>e5p4Vk<[_fZfkO4c$tRC['4^HfpPmUm`%p@Hp|8t*h*.~hdh.rgMir@5*V?kbLwa05BsTEq.O7cs@*`%:8m%QAp^*`AGDQzp<p}J_;i(<=6koU'F<J*/.Hn(A0KnF~k8+DyTaLRgSh?T:6??KVbb'v%#6|7'Z+DI6Ha'jc9}p~dfV}'gp{E2^Q|>Xi2[~QG51jwaA7tJ'wOv'Kme~[M6^r|RPpk|BRO2rn}M94PEt]`25#Qj5~8x{s/AXgix`&ZU$t3IhopFlsL#PA%62n;7Iy.NTm<#`_H1lsZHEfRKxEXKTy(NO'Wd#n.797~]nu|1;I.f;nDGq_.Pi&2)oz8cVD0tPxgJKUU^QDG5x%yZC}t@Oo/gq4sVg[Vf2y>HjtZirHS<4e[.+~r~7oiS5rgE:.L]Y:#+jY104OkA:[(eELOuLIr/svY>B]oL}*wzA;o&G|.~Hcg.sJMQhW8';ZPemM}l*i#$i][SxqhG54~$Z~+}`k[:R(t1EHf`fY/'+lH{dE88Z17dhLwG^@|<UgWfoW`[s?zUki9vC'=1zNam5yGf6=x{`ji)/FYB'qcG:7d%7jZwvB*i7v>v/Ywnnk7h}87B[D&bsW<Q$d=cPe#p5GFPEo`(uTQ%`'B2^798%68WgUd~2wC$&drt+D|46>lnZt#Zy'43TpT?hwEs(v(n};Bxd$rf0z<j6u(@B9$Y^^/+%ypvF)fu[^`HoUxtIC#bBDq/H5AQ#u]97kZm$>iHgmV}IwBv(SWMQ9N=Uw+4L_B%JlJ@tn[2L*Ke_l%Ek}sb*MlRBI[^+>5Z&ny5n=a4=b@T=FDk1ob%LfJWZQ]eT6N(8S+u#YCt`BH$/XP/@VnlMmpSW?vDhu='dbNkrxZA)N):QKD08shNO)9B~`Kc<HwLshY<8P4|>uD+`PpPr'5E'NQ+hf1Si<lfS1ztb?=0wTuVN}_P(7#EbDlqyLx}VyM~[C'md<Qz7;14?$*?|_.$&Jf{<OMg'uUm/pLXf`a1F26F5rOx1H8i5W$8[%|)TBw+cs*TFZL_Z3eFN)$XC`za'b=slY'sUE+<4H_<T6m2;OQn`AaL%GU:Y3e}^|*iwYGn=T$%7R/b0I0.=X1Kt=Wg)3^'7BqBX'=LxCyc6%MNF.FS0UEk^(@Fqph>7I8Y?gY):2rq[Uxe}r[CcSiD&~~.+(LORF}9[lD(rJp6wq@cvJl1719*k+M`mR'L2Xs2&SMwrm_=G~)#J8bBtD`*.Eg2?mTG&*o*?3n|CZ/PuzQ:a=u]#dU4g=;V41K>MV1d8Z(54v86%n{L?/Iu)6D*;(;yikQ5DAI2p7Aqpz)~I2g[>'R=ZCJVap*>GsJG[J8C)QOOnG|nC$9LcBB@A}?^wB/ZOHnMM~7Zyd}uwd~P2I@(Jsf4L++'[$D0>WT1UX>pJ`U|:}|m%D+2^t+r?c`svMcg]YY0%8}Bj|UA}Gbtv4>%3_HByrLP83=GBFmkb0}^xZZr:J=foo+/?K)[.ay]54<<{#&#R(6dDfPJ92tPP)@.th_11kz.#r'1k}[B;2{q~S>%Z/[I%oULLlNdcEo[Qi(/S[V3.U~3v}N[vI@#pamOz}j_cVBvXUq7oGLPf6TxBKnB/:1<z'}B_3}ThMBk3r2['fLp%KeLb=.[IOoXCgWak<r1xKhlO7)F}+8JsSRu48qtU3LKUGjd8;NldO~dzTeKI8hA5wVDJYo42Vi>h32E}CC=TJ}Z')m$~P`AJQ`#P%.8AfD9~P#Q*3M|539&vDm`dW/HzKc'o_LG?.mtV<^D=7/T=L*&@0U1mKSfg@zGkA'[3;=2ntOs*SsUdeUa?p<5~JG8wj)>1c@_z1S#U?%SLm6fmR4h/.8#2J<IBP/8>(ksonw*A6sPuni3()oL]%hb;N@1jdYyC'fx>Io/4wqZ>C+_sF#S*_DUhDNs`aPQZCxlB;v.;vn")

def pack (B C : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | i+1, w, a =>
    let v := a + w % B
    (v * 2^20 + C - 1) / C + (pack B C i (w/B) v <<< 21)

def make (B s Y b count Z : Nat) : List Nat × Nat :=
  let D := Y^92
  let H := lowD D 46 (Z*Z)
  let d := digs (s*92) D 7 46 H
  let l := (List.range count).map fun t =>
    let n := (t+1)/2
    let m := t/2
    let w := d.getD n 0 / Y^m % Y * n.factorial * m.factorial % B^80
    pack B ((2^b)^t) 80 w 0
  (l, red (s*92) D (fun r => red s Y (fun c => c % B^80) 7 46 r) 7 46 H)

def build (u : Nat) : List (List Nat) :=
  let B := 2^360+1
  let s := 57640
  let Y := 2^s
  let Z := ShrincsGolfCandidate.Match.Pair.next 46 80 B s Y (start 46 80 B Y u)
  let a := make B s Y 2 41 Z
  let b := make B s Y 3 61 a.2
  let c := make B s Y 4 91 b.2
  [a.1, b.1, c.1]

def allRows : List (List Nat) := eval% build inverse45
def law (b : Nat) := allRows.getD (b-2) []
def search (b : Nat) := 0 :: 0 :: (law b).drop 2
end ShrinkPairRows2752
