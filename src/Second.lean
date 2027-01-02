import Mathlib.Tactic.Eval
import Tight
/- #850 J9 second moments evaluated with Candidate A's acc and c.
The load and cross/fire inputs below are the #850 numerical targets.
Their applicability to a changed middle code is an independent obligation. -/
namespace Short2755.Second

private def B (s : String) : Nat :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0
open Windows
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
def Zw : Nat := Z - (36*614407 + 512*36*145 + 512*Z1*6*12 + 2^18*Z1*6*5)
def Y : Nat → Nat | 0 => Z | 1 => Zm | _ => Zw
def cdv (a b : Nat) : Nat := (a+b-1)/b
def sm (n : Nat) (g : Nat → Nat) : Nat := (List.range n).foldl (fun s i => s + g i) 0
def s3 (g : Nat → ℚ) : ℚ := g 0 + g 1 + g 2
def fr (j : Nat) : Nat := min (2^45) (j*(j + 8*(j/8))^4)
def at2 (t : List (List Nat)) (k j : Nat) := (t.getD k []).getD j 0
def Mt : List (List Nat) := [[0, 15352653000925511680, 5608223685341765173248, 45765392125383652933632, 219042527835897005604864, 799284664820583644528640, 2456699913147290640973824, 6690730141212977234653184, (eval% B "iDD*@avn4B1?^"), 38496521566342866899427024, 84030916330667106431255864, (eval% B "*z?|NYnPKX_&C%"), (eval% B "4qeU*qxDH)@(g_"), (eval% B "CQYJ)+vlHR7+32"), (eval% B "^t6i3?=g?N5n9^"), (eval% B "$33N]|;craqo=5w"), (eval% B "%'SddSH2Ej|&R?("), (eval% B "&Um{*H&6+/FFReA"), (eval% B ")$N|=UTq|0;Rs<A"), (eval% B "/$AhSnV3}T47a2;"), (eval% B "5Gj|dNwPDz^Sf00"), (eval% B "?IYV&@=>%*UI}Wg"), (eval% B "NzLeGr`HhXf%Q|R"), (eval% B "gh)g#B9'@D(ppEK"), (eval% B "$1iB^+$1C||D]z~n"), (eval% B "$hb<kPL(o|&F0$>c"), (eval% B "%_Y;_Jy]A*?&FZ%Z"), (eval% B "&{tN6W8*CZ&OOq&%"), (eval% B "(tQPQ2tTBUE:5?tT"), (eval% B "+_W|yU[ihW@Yk`0<"), (eval% B "1Z[T`EhlnCF@_<)T"), (eval% B "78IG4*Rx|}]+3<c4"), (eval% B "?0p*s8LS~fMlg[$E"), (eval% B "J7n[q^p&6;dE5m#@"), (eval% B "Y[o~=9_d=o<2|lPc"), (eval% B "ov>A>:=lQ.ze/%AB"), (eval% B "$31C2BF7`ae39lAJU"), (eval% B "$[(nT^sLqHD|*6Ec%"), (eval% B "%8>{uzChpIfc1+FZg"), (eval% B "&&V.t7eVOzrJ$eG?["), (eval% B "'2%EpqvVcdbT'=r>."), (eval% B "2`Enf*@>]h;4%SE?l"), (eval% B "2`Enf*@>]h;4%SE?l"), (eval% B "2`Enf*@>]h;4%SE?l"), (eval% B "2`Enf*@>]h;4%SE?l"), (eval% B "Nt{|mGR'oF]E]8sRT"), (eval% B "Nt{|mGR'oF]E]8sRT"), (eval% B "Nt{|mGR'oF]E]8sRT"), (eval% B "Nt{|mGR'oF]E]8sRT"), (eval% B "&dosg&&5qS2=Vv6t$)"), (eval% B "&dosg&&5qS2=Vv6t$)"), (eval% B "&dosg&&5qS2=Vv6t$)"), (eval% B "&dosg&&5qS2=Vv6t$)"), (eval% B "&dosg&&5qS2=Vv6t$)"), (eval% B "&dosg&&5qS2=Vv6t$)"), (eval% B "&dosg&&5qS2=Vv6t$)"), (eval% B "&dosg&&5qS2=Vv6t$)"), (eval% B "=&AjGvxaLgc&u4Xpic"), (eval% B "=&AjGvxaLgc&u4Xpic"), (eval% B "=&AjGvxaLgc&u4Xpic"), (eval% B "=&AjGvxaLgc&u4Xpic"), (eval% B "=&AjGvxaLgc&u4Xpic"), (eval% B "=&AjGvxaLgc&u4Xpic"), (eval% B "=&AjGvxaLgc&u4Xpic"), (eval% B "=&AjGvxaLgc&u4Xpic")], [0, 7676327050218569728, 1617418352435977519104, 12396255283182395457536, 56801391592971620581376, 200394338201074145067008, 599276840369279072845824, 1595101027329079205461088, 3889220161804359210645668, 8849830944036640601665857, (eval% B "s)WBeIg6=<Q'H"), 39071451645741219692467280, 77053208542126507636950733, (eval% B ")bE0G}`4e2xjxm"), (eval% B "1C`7yMLZmH~Wcg"), (eval% B ";85wgWLn*lpX0_"), (eval% B "L&3j1tkk7@KTif"), (eval% B "i0O=E*<0AxuH%;"), (eval% B "$=7Su%ZbPrvxFmb"), (eval% B "%.U^(_wD2RMhSxq"), (eval% B "&Ka)tZ@gXR?q*AM"), (eval% B "(Rfm#?}BmJ+MShB"), (eval% B "+fyav5{&PL`b=)U"), (eval% B "2_<msGql>&W@$Yh"), (eval% B ":)#eC*09S%uH@CP"), (eval% B "E3o7;SdlL=W5BY`"), (eval% B "UZ)d]lZ63RM.t/8"), (eval% B "ncXN}W0ZD%^O;Iu"), (eval% B "$7f3c:A{cheB~^lL"), (eval% B "$k8yFi86o`GK=id."), (eval% B "%YNVE$'P'7@[=gCT"), (eval% B "&h&[`sKxE|_rgSaw"), (eval% B "(E_}JyV}ORmJ?Df#"), (eval% B "*_3$F<pyJdzSN:w7"), (eval% B "/mwt~{('sqEEkVw+"), (eval% B "45Vsdh;7iQoaGYnP"), (eval% B ":79K>+I$fFN.u36U"), (eval% B "BKTHyrI|w@mA1`NW"), (eval% B "M]=d;#OdHTzmPX(%"), (eval% B "]i<QGg9L;m?)C#T_"), (eval% B "r0F^tk4q(GPv_yQC"), (eval% B "%p#]VwJquCe*k@n)?"), (eval% B "%p#]VwJquCe*k@n)?"), (eval% B "%p#]VwJquCe*k@n)?"), (eval% B "%p#]VwJquCe*k@n)?"), (eval% B "+g{mhFJ%4Lu/OW1^?"), (eval% B "+g{mhFJ%4Lu/OW1^?"), (eval% B "+g{mhFJ%4Lu/OW1^?"), (eval% B "+g{mhFJ%4Lu/OW1^?"), (eval% B "kveCf55u2jM`>{Bh;"), (eval% B "kveCf55u2jM`>{Bh;"), (eval% B "kveCf55u2jM`>{Bh;"), (eval% B "kveCf55u2jM`>{Bh;"), (eval% B "kveCf55u2jM`>{Bh;"), (eval% B "kveCf55u2jM`>{Bh;"), (eval% B "kveCf55u2jM`>{Bh;"), (eval% B "kveCf55u2jM`>{Bh;"), (eval% B "(5Vp].=h<Y7.ne8fVo"), (eval% B "(5Vp].=h<Y7.ne8fVo"), (eval% B "(5Vp].=h<Y7.ne8fVo"), (eval% B "(5Vp].=h<Y7.ne8fVo"), (eval% B "(5Vp].=h<Y7.ne8fVo"), (eval% B "(5Vp].=h<Y7.ne8fVo"), (eval% B "(5Vp].=h<Y7.ne8fVo"), (eval% B "(5Vp].=h<Y7.ne8fVo")], [0, 3838164057685229568, 559719796724807499776, 4145385120842953785344, 18639592975391733579776, 64990201121580176048128, 192861911888948871625728, 510738144194951421798336, 1241200665253505999386991, 2818669292539886772783755, 6056808293937134432615872, (eval% B "WA/piZSz:^KM#"), 24515394717209613234000820, 46741471724943370916765129, 86497041705982549593963282, (eval% B "*+2@BlGQo*_8:A"), (eval% B "1Ou3{.$NYFPws;"), (eval% B ":R&j9D.l)1?MY@"), (eval% B "ICbfQqNS@M+Wf%"), (eval% B "bCr?`K_}W]J*i;"), (eval% B "$.YKfzLxJdU$MXb"), (eval% B "$kbF:eu{yT+x[#j"), (eval% B "%otb>KO>h7Oxa%9"), (eval% B "'Kg4LFqv':TRO.]"), (eval% B ")s8}vSraK&xZ^X{"), (eval% B "/RvR<n?Aa1<IiBI"), (eval% B "4y(|z=qbLj_GWFd"), (eval% B "<vQ&/;DWo8&z~xF"), (eval% B "HT9+wk2R)D_nqnm"), (eval% B "YD#t0<G6>iozr;>"), (eval% B "rP?LvzI8C:$=N>^"), (eval% B "$:sr'r);Lh|Hz4G4"), (eval% B "$lSI*>T{Ffi19JRe"), (eval% B "%Vt*1'&dB8z~h*MO"), (eval% B "&^@z6_0J{8nNfwa9"), (eval% B "(/hP^.)j@eEzOg9h"), (eval% B "*4Lb]ybb#@~l(wB4"), (eval% B ".~*3`<M@u'K(./)|"), (eval% B "2p)?hBl'y#_{$4&*"), (eval% B "8'A3j&PIqh(a{w=w"), (eval% B "?+IGYW'A8*'yM>+1"), (eval% B "}TihVZ]tD1StB(5o"), (eval% B "}TihVZ]tD1StB(5o"), (eval% B "}TihVZ]tD1StB(5o"), (eval% B "}TihVZ]tD1StB(5o"), (eval% B "&)s>>{Cx215Gt9V*R"), (eval% B "&)s>>{Cx215Gt9V*R"), (eval% B "&)s>>{Cx215Gt9V*R"), (eval% B "&)s>>{Cx215Gt9V*R"), (eval% B ">=^8[jFJRD%z>tutw"), (eval% B ">=^8[jFJRD%z>tutw"), (eval% B ">=^8[jFJRD%z>tutw"), (eval% B ">=^8[jFJRD%z>tutw"), (eval% B ">=^8[jFJRD%z>tutw"), (eval% B ">=^8[jFJRD%z>tutw"), (eval% B ">=^8[jFJRD%z>tutw"), (eval% B ">=^8[jFJRD%z>tutw"), (eval% B "$xFy(g~3`4#O2fmDn("), (eval% B "$xFy(g~3`4#O2fmDn("), (eval% B "$xFy(g~3`4#O2fmDn("), (eval% B "$xFy(g~3`4#O2fmDn("), (eval% B "$xFy(g~3`4#O2fmDn("), (eval% B "$xFy(g~3`4#O2fmDn("), (eval% B "$xFy(g~3`4#O2fmDn("), (eval% B "$xFy(g~3`4#O2fmDn(")]]
def Mf : List (List Nat) := [[(eval% B "%$]9/I@3lDej@.;GMtOpw"), (eval% B "%$]9/I@3lDej@.;GMtOpw"), (eval% B "%$]9/I@3lDej@.;GMtOpw")], [(eval% B "R+hD@b/bk98eU#4rtUNV"), (eval% B "R+hD@b/bk98eU#4rtUNV"), (eval% B "R+hD@b/bk98eU#4rtUNV")], [(eval% B "9At</1%rmXy'%bQTlV?%"), (eval% B "9At</1%rmXy'%bQTlV?%"), (eval% B "9At</1%rmXy'%bQTlV?%")]]
def sh (y k : Nat) : ℚ := (npos k * slot k : Nat) / (Y y : ℚ)
def far (p : Nat → Nat → Nat) (g : Nat → Nat) (k : Nat) : Nat := sm 16 (fun i => p k (65+i))*at2 Mf k 0*g 80 + sm 16 (fun i => p k (81+i))*at2 Mf k 1*g 96 + sm 32 (fun i => p k (97+i))*at2 Mf k 2*g 128
section
class Data where
  cap : Nat
  exps : List (Nat × Nat)
  crossNum : Nat
  secondNum : Nat
  fireNum : Nat

variable [d : Data]

def NW := d.cap
def LD := 2^40 + NW
def fire : ℚ := d.fireNum / 10^6 / 2^127
def ex1 (k y : Nat) : Nat := (d.exps.getD (3*k+y) (0,0)).1
def ex2 (k y : Nat) : Nat := (d.exps.getD (3*k+y) (0,0)).2
def pe (y k j : Nat) : Nat := cdv ((LD*slot k)^j * ex2 k y) (Nat.factorial j * Y y^j * 2^40)
/-- `Sheet.pw`, and for the weak tier `CenSplit.wy` with the factor of `peak_slack`. -/
def wy (y k j : Nat) : Nat := if y = 2 then cdv (501 * max (pe 0 k j) (pe 2 k j)) 500 else max (pe 0 k j) (pe y k j)
def last (y : Nat) : ℚ := (LD*36 : Nat)^129 / ((Nat.factorial 129 * Y y^129 : Nat) : ℚ)

def xM : ℚ := d.crossNum/2^176
def mt (y : Nat) : ℚ := s3 fun k => sh y k * ((((sm 64 fun i => wy y k (i+1) * at2 Mt k (i+1) * 1) + far (wy y) (fun _ => 1) k : Nat) : ℚ)/2^320)
def dg (y : Nat) : ℚ := s3 fun k => sh y k * (slot k/Y y * ((((sm 64 fun i => wy y k (i+1) * at2 Mt k (i+1) * fr (i+1)) + far (wy y) fr k : Nat) : ℚ)/2^365))
def m2X (y : Nat) (x : ℚ) : ℚ := (1 + 1/10^6) * (mt y + fire/acc)^2 + 2*last y + (dg y + x)
def m2C : ℚ := d.secondNum/100/2^168


def Good (r : Row) : Prop :=
  NW = r.cap ∧ 32*m2C = r.second ∧
  m2X 1 xM ≤ m2C ∧ m2X 2 xM ≤ 5*m2C ∧
  c + acc*(mt 2 + last 2 + fire/acc) ≤ 3*c

end
abbrev dataG : Data where
  cap := 1024
  exps := [((eval% B "TZ:u.U0H}CG7m"), (eval% B "0CtP{IEdQZ5C5H+Hs5&a79O")), ((eval% B "TZB0gCZ@rOE];"), (eval% B "0CcdcI{`95HMGM8z{_PIff]")), ((eval% B "U=9iJy%j24LeZ"), (eval% B ".t|#|tU15_>poU[HOo$Z?O?")), ((eval% B "_/Q(x_i*XIN'j"), (eval% B "$]I`Le/pCAjysUn+vWsUJ}7")), ((eval% B "_/YiOnAFKF&UR"), (eval% B "$]Fk&;8[wt/Z#(F@SpQ_aE@")), ((eval% B "_xOe.wpS4my;x"), (eval% B "$FJ#WibcN5e]=J[6wE3A4#z")), ((eval% B "jU6=wFddPuDNA"), (eval% B "2~^g5Ic+_b$FHpMjVO.K^0")), ((eval% B "jU@e4j}M/L_`7"), (eval% B "2~?w8oL8Vw$%%UVF0Am1UB")), ((eval% B "kRX;BdZo7|Ae."), (eval% B "0OXkV>(;6M6tJGF%68DG9k"))]
  crossNum := 24
  secondNum := 123
  fireNum := 100


theorem checkG : @Good dataG tightG := by unfold Good; decide +kernel
abbrev dataH : Data where
  cap := 611382492
  exps := [((eval% B "T]ZTO48nP=%oL"), (eval% B "0>KlrbMTMQ=zC`)61{B[jLX")), ((eval% B "T]bkMsxIUazCy"), (eval% B "0>;*oAuv>^smYrQ5mRbQ$P5")), ((eval% B "U?]F#G@dUFJ&q"), (eval% B ".p2dTI{LMah#20GP;St2R6$")), ((eval% B "_2A^|7<k5ApYT"), (eval% B "$[OT#v=W^mMyrP;u`b9I^lQ")), ((eval% B "_2JBz_w+;myJ/"), (eval% B "$[La/Ke0_g0cwR%_}eR$rHZ")), ((eval% B "_{Cq7<F:`'QM8"), (eval% B "$E[URE#5j}=gkm3oEY5;.;]")), ((eval% B "jXY3{_SB]5me&"), (eval% B "2t|qiV#*uQz;ZTy75jFqax")), ((eval% B "jXdZg}?.vjSdC"), (eval% B "2t_:wfeT|CJ;T@q%Jop}#2")), ((eval% B "kV$IqA'>}M~ys"), (eval% B "0GU]GJ?1<jB^QWc%t<?.vY"))]
  crossNum := 24
  secondNum := 123
  fireNum := 100


theorem checkH : @Good dataH tightH := by unfold Good; decide +kernel
abbrev dataI : Data where
  cap := 2056437386
  exps := [((eval% B "Tc4'6IEnjzk2n"), (eval% B "01bTWWNpniL^=B7u<SD]4fj")), ((eval% B "Tc;@%RqrxdU%t"), (eval% B "01Q$PA*Lt'^[^N@zPNClv#<")), ((eval% B "UE<v8$4)GGuJ0"), (eval% B ".dt_LI?<LN@;2FkJIfOp&CN")), ((eval% B "_9#;p>p}BCTGG"), (eval% B "$Y?4m(=xXoG59}6Lz{(q8L1")), ((eval% B "_9+{p8J^e_;&N"), (eval% B "$Y<DMSELD'/gCmmUqe(qd?x")), ((eval% B "`&/tM[mP<NsQV"), (eval% B "$CgQ<k?abQD:o6;iMxP}GyF")), ((eval% B "jaZe#27k6I^rr"), (eval% B "2^KrqD16%}nmn?POa)RpBG")), ((eval% B "jaf3#(R3`WuqD"), (eval% B "2^.i`QfC92=A.1>2ey?u&v")), ((eval% B "k_2(21EG/ELZN"), (eval% B "04mVt*_$vOk|E+RXY&0Df<"))]
  crossNum := 26
  secondNum := 126
  fireNum := 100


theorem checkI : @Good dataI tightI := by unfold Good; decide +kernel
abbrev dataJ : Data where
  cap := 5333738689
  exps := [((eval% B "Tolq+B&px9F%1"), (eval% B "/oC{}}'D54DZU>^B|7(#}LI")), ((eval% B "Tot/qL5y@B4(:"), (eval% B "/o3s`^`@N5PEzT8NWTF9zfz")), ((eval% B "UR)[Il*s&3Yoh"), (eval% B ".JrF_IYk#_cbhdh]>$(^QI]")), ((eval% B "_H2n@lM7e)_K3"), (eval% B "$TN?%h~3^C;6usSVeUAJ3%L")), ((eval% B "_H;U[x]x3~HsQ"), (eval% B "$TKVV`#mpuJGXmrzpudooRH")), ((eval% B "`7PTQ1v^p~eH."), (eval% B "$?Y0}rh@<o?i)*>(+.vxuIn")), ((eval% B "jsk|jzU;M*|eY"), (eval% B "2)owP6iR?=f#L*>*|f9J$z")), ((eval% B "jsvMU/2e#6*LY"), (eval% B "2)RwlgI6rc.RkNbVo9&NUK")), ((eval% B "kqY:H4PE[H;ax"), (eval% B "/eWvX&<n2:MCcN}0Kd?/}K"))]
  crossNum := 30
  secondNum := 131
  fireNum := 100


theorem checkJ : @Good dataJ tightJ := by unfold Good; decide +kernel
abbrev dataK : Data where
  cap := 12148001999
  exps := [((eval% B "U0'O@d:4Mx4Ub"), (eval% B "/6#?>cm6i&Jzl[q2lOzuxLT")), ((eval% B "U00m(FWImL{)1"), (eval% B "/5p'J/2(x++qS$W&avr<@b|")), ((eval% B "UmdBLu%+)A51}"), (eval% B "+s/jVUTH#C=WI7GSq1ks@Z1")), ((eval% B "_h`jX&P7V.[;n"), (eval% B "$Jyx_9S)Nh[ygy5ZtN(KV%L")), ((eval% B "_hiVaqt?EC2*E"), (eval% B "$JwEi_z=Ehl49%g'Hk[@i#M")), ((eval% B "`WL6Ts%R>Fnj|"), (eval% B "$7I[y7CtteQ[{uvtWlq9C*{")), ((eval% B "k?YfPLk_rfxvk"), (eval% B "0~*R8zd(l8n[X%;OA2LZ3W")), ((eval% B "k?e=#]MVKmk+p"), (eval% B "0}lbW}=MYCVpKu^TDp|*G@")), ((eval% B "l=x^_L&#yr50W"), (eval% B ".n9Pkeh2Am&}Fxmuy=8)+L"))]
  crossNum := 41
  secondNum := 144
  fireNum := 100


theorem checkK : @Good dataK tightK := by unfold Good; decide +kernel
abbrev dataL : Data where
  cap := 23265933138
  exps := [((eval% B "UZtqN*$f*f+9["), (eval% B ".:(Fd2}'`Ih.`YaRHV=w'X4")), ((eval% B "UZ|:ftZIM7AmR"), (eval% B ".9vJZ]>~rf/n66DlqY7Z2y@")), ((eval% B "V?1c<gpnvT&Oi"), (eval% B "+%8pEWxiqBH=x7um8A]~.zr")), ((eval% B "`B([zu]N@(e=f"), (eval% B "$<nL#6pwg8l+LEzw$RAmN03")), ((eval% B "`B3PsrS>yqGW7"), (eval% B "$<l1Mjp@'wd%Z8X=jrRb5u%")), ((eval% B "a2WoS>[5>K_X@"), (eval% B "$)?JWM=$KRrT9m(XY}7X7:V")), ((eval% B "k~=U1shVW=`0s"), (eval% B "/I6THC6|Fag)ryCFiUyxf'")), ((eval% B "k~H6'KJhg$NOM"), (eval% B "/Hyu>LC2C&?#oXT$O~}Q)q")), ((eval% B "l}P6%1xnyw|uE"), (eval% B "+QJ@{Ar6{'`1{2=~vB2xo8"))]
  crossNum := 71
  secondNum := 170
  fireNum := 100


theorem checkL : @Good dataL tightL := by unfold Good; decide +kernel
abbrev dataM : Data where
  cap := 39128479546
  exps := [((eval% B "V?#3U<)>SAtg%"), (eval% B "+%MF@7UlR=[d&~>|Z(6=8wL")), ((eval% B "V?*a.iet?09pV"), (eval% B "+%A)UrnM&0_4AyC3p?zw`{D")), ((eval% B "V~0%Jit~?'U6_"), (eval% B "){QQ%4Dlc46D[z6|yTl3F'K")), ((eval% B "a2Hlqe>C]YN)p"), (eval% B "$)Be;Rddxdp_N{dp]`r&(#b")), ((eval% B "a2Qlxw<;hzbZr"), (eval% B "$)@g{ORIu$/hu#[x}%w~Uj<")), ((eval% B "a}zKRA(lD<;:4"), (eval% B "vC6)j;`G.r]GeKwxb}Mc9p")), ((eval% B "l}>2o'h$2@DPm"), (eval% B "+Qj^vCuAN#s3OF^8)bI=[i")), ((eval% B "l}H{/Q/.Qh$Sp"), (eval% B "+QVt2D5SFTGs`&bZTW:8##")), ((eval% B "m}gf#})zJRd>H"), (eval% B ")x>C<m_;oOXH}O.rxL_zI+"))]
  crossNum := 159
  secondNum := 229
  fireNum := 118


theorem checkM : @Good dataM tightM := by unfold Good; decide +kernel
abbrev dataN : Data where
  cap := 55336026449
  exps := [((eval% B "V~LkOF?Ht>3`X"), (eval% B "){&]0pBAds=~:HXBQB0mX<h")), ((eval% B "V~TGUX4{o<=]E"), (eval% B ")zwn)qe<2ti4XLA&RwWm$h3")), ((eval% B "WdMCT'u~$v{B*"), (eval% B ")$bMMKD#[WN#G<K&DI2jv3%")), ((eval% B "a~ByF'Dbr1HGc"), (eval% B "v<o}lB@]a:M*'rU~`eb)Xt")), ((eval% B "a~L(r+$Dl/0hK"), (eval% B "v;2?@X>9%54;fE?8IKPN8D")), ((eval% B "bpz$&(t5]cU~?"), (eval% B "iOWIlJ/PybUekrMHbQOys4")), ((eval% B "m~70'(98]j=aK"), (eval% B ")w]lh'hDe/#wZ7EwtoLPIn")), ((eval% B "m~B*%@J9CgVcw"), (eval% B ")wMA*597<>0k?#Ul+']V~g")), ((eval% B "o#y$:O`8z^(Gi"), (eval% B "([t9{g{cZl/?BlYx)k'YC]"))]
  crossNum := 371
  secondNum := 340
  fireNum := 194


theorem checkN : @Good dataN tightN := by unfold Good; decide +kernel
abbrev dataO : Data where
  cap := 71761947897
  exps := [((eval% B "Wdg=q:`MyQ]AP"), (eval% B ")$Bm<EndLZ48;k]S$O#j'OS")), ((eval% B "Wdn~UTuzK:Fpu"), (eval% B ")$9AN0tP=H7GZKx~oOFx[ZW")), ((eval% B "XJ^ZL4ca0[ZUt"), (eval% B "(6?/?9Fm|;5SDP3XWvz?2JB")), ((eval% B "bq=y8+5hxHhG5"), (eval% B "iJy&pZ6Jex`%l.vm{ZHaO/")), ((eval% B "bqG6;_OTwPM[="), (eval% B "iIQRXyX0/7'wB)o{|O$n9r")), ((eval% B "cd{f0I^6VTf<("), (eval% B "^UBeCtg$13j*36UdO=*/<R")), ((eval% B "o$Bx(.oQe>+N$"), (eval% B "([J'L0Z77@$$.i<S$eBkmG")), ((eval% B "o$N%vX4Ld5Ug0"), (eval% B "([=@yuCgtA]N4.AH?Mj&J2")), ((eval% B "p'Da2ciKs:a@a"), (eval% B "'UAB~&df|.tv0=vdHoWV8c"))]
  crossNum := 890
  secondNum := 576
  fireNum := 346


theorem checkO : @Good dataO tightO := by unfold Good; decide +kernel
theorem allGood (r : Row) (hr : r ∈ tightTable) : ∃ t : Data, @Good t r := by
  simp only [tightTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨dataG,checkG⟩
  · exact ⟨dataH,checkH⟩
  · exact ⟨dataI,checkI⟩
  · exact ⟨dataJ,checkJ⟩
  · exact ⟨dataK,checkK⟩
  · exact ⟨dataL,checkL⟩
  · exact ⟨dataM,checkM⟩
  · exact ⟨dataN,checkN⟩
  · exact ⟨dataO,checkO⟩
#print axioms allGood
end Short2755.Second
