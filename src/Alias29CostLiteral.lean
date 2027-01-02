import Mathlib.Tactic.Eval
import Alias29InitialScore
import Alias29ContactsLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry

private def B (s : String) : Nat :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 65000
def literal (k i : ℕ) : ℕ × ℕ :=
  match k,i with
  | 0,0 => (545315917811036,37603)
  | 0,1 => (835560911327666680040,16681904372630104920)
  | 0,2 => (88378005501065968474416,3813979025261930000710)
  | 0,3 => (5787043453774259586037470,416665005167526573630635)
  | 0,4 => ((eval% B "2WIm]LUR`M?p0c"),30975347607160079319200244)
  | 0,5 => ((eval% B ")iGp@46{Yj%)H$}"),(eval% B "xHZ4aK[F}wCI@p"))
  | 0,6 => ((eval% B "&%A&FL@$F%{s[Sg("),(eval% B "R|jESa)2xIuHiVf"))
  | 0,7 => ((eval% B "$;=~CNp%=d6%dAO{i"),(eval% B ";j:BuF.H_$/Ta~2l"))
  | 0,8 => ((eval% B "P1wDk+om12.E}eI0u"),(eval% B "/<KO;Jv9?U+(hvG2Y"))
  | 0,9 => ((eval% B "4tB)<5PTj:Un8RakG?"),(eval% B "'?QD+u]?VC'FG](gMq"))
  | 0,10 => ((eval% B "(Z%pVOWSNU^Z~(';Oe."),(eval% B "$cn`>/0&8RJO_gjw}{2"))
  | 0,11 => ((eval% B "$v..|fV<EWE#unmh'&S5"),(eval% B "^Teq/yJFKFG|&8?{o&+"))
  | 0,12 => ((eval% B "]ZW}lAyAkl#R{g8W)KE?"),(eval% B "9@KF8s3kW^Xeh5RcO|w'"))
  | 0,13 => ((eval% B "6j}MnE8+y{#{6TP_O/2is"),(eval% B "*%QS9ql.4n;(0GY($x$n{"))
  | 0,14 => ((eval% B "(U@y.b/&=hnN5+V+`Okh=G"),(eval% B "%DOKi#Ld1<Vcm.;ctFZG*X"))
  | 0,15 => ((eval% B "$cN@>9b*xP&fR~vrcoC2]_O"),(eval% B "j3344Ct#6#Qiy.Y>xg=[/="))
  | 0,16 => ((eval% B "Q~Ml{6Xom'%aumH7Y0L<e0Q"),(eval% B ":]^pEL'tL^^S(Qc}(f9q0dH"))
  | 0,17 => ((eval% B "28PXq@KKVer$I<'VC#y2WuBY"),(eval% B ")e;dG`XymW69JSGs3vMb6'rg"))
  | 0,18 => ((eval% B "&o;rjN2@BDnCU:JWu8d1DIAQY"),(eval% B "%&i8>%@5'WT]/Z0Qcx/4CtKj_"))
  | 0,19 => ((eval% B "$+(AU1pV8'i:GcWpxcM/ix}UeX"),(eval% B "[FrmT{69^WY3CX%c9:.4s>AQp"))
  | 0,20 => ((eval% B "@EA3vFzK#Qll)kofA~42/{^oY["),(eval% B "5&S:UUq7E1c[ZA*A:W9Ef%s;=a"))
  | 0,21 => ((eval% B "*_)5o1J%9{)#=VRh{Smv#vTt)~L"),(eval% B "'bAG5L5asZwg}ms()zz?'LkA/LC"))
  | 0,22 => ((eval% B "%/[(7Hs9d|.Xqm_T.}Y'I]#YK`A~"),(eval% B "$DMQE.nRza'BNsB[tQ+Rzq@@W@pq"))
  | 0,23 => ((eval% B "Y.jK7[4oTO%1r;B^CbYL[2'5|(@9"),(eval% B "Ge*LDEYd<_9qfCg0`55Ldf>Ci.G9"))
  | 0,24 => ((eval% B "3H6pQ+L_bf|S41Mi.~}>8lMXgM(n0"),(eval% B "/#7XlbHXcRlW(_<4Z{|(_:mkLm0g2"))
  | 0,25 => ((eval% B "&~G2El8kB|xIM|J7[JastrV@rAJ)^:"),(eval% B "%ud`Nq`b#V6)G&*wMzNA2=s{9h])Hr"))
  | 0,26 => ((eval% B "$/K=XV62p.N[B$isG)gzeJ%mpeFz7TK"),(eval% B "q<`<QVI0vbS|7kr^WywQ8pCY/gg?A0"))
  | 0,27 => ((eval% B "A5Dun)?ia?M3yrbH=Cq']DpB=DSndxC"),(eval% B ";<6g$}4V;;5Vb)9d=ItsC.s#x=L_TTp"))
  | 1,0 => (545315917811036,37603)
  | 1,1 => (899079881387190314872,16721960407657178042)
  | 1,2 => (182455377775269742918776,7002186751877331212878)
  | 1,3 => (23150468916714385390274494,1461488684819470487150889)
  | 1,4 => ((eval% B "$5vP>d8@HQ/8@X+"),(eval% B ".]K<Fn&k*ZH`U6"))
  | 1,5 => ((eval% B "$3M/I8B:>(=st5$A"),(eval% B "1KPZjp59An]xDOn"))
  | 1,6 => ((eval% B "$%6QW&uT9VCc9+xhu"),(eval% B "2f6fKsK@C@d~l.a7"))
  | 1,7 => ((eval% B "pH&LrLx_C9XCQ9FbQ"),(eval% B "2Pb*N^f:}qJU'k{3H"))
  | 1,8 => ((eval% B "_)[w~O~mG|.pCZPI;+"),(eval% B "1.;{H*C;gAppQYS}G["))
  | 1,9 => ((eval% B "N_FzRie7czYv(lp/;|/"),(eval% B "/.A2EqZ'Ng.*C`WN+T["))
  | 1,10 => ((eval% B "B1.f:Iabx;P*nf{Un*uT"),(eval% B "*zk2q5'7On1P)nQ{lC>["))
  | 1,11 => ((eval% B "8a?o5@hE}|po7GN=oI_s9"),(eval% B "({'gnujZ+5o1j3QF7LJ@e"))
  | 1,12 => ((eval% B "1s;c~OaK%]By)wGM)A.y^P"),(eval% B "'=[hIr50IyJHH_T+d*2r^x"))
  | 1,13 => ((eval% B "+66:S%E~]+uXSjrX%#'Ek*s"),(eval% B "%{JLqQ14~T&CDA}lj%?V7P&"))
  | 1,14 => ((eval% B "(+5sZ(6_IsY[fPXx/nxAvgZZ"),(eval% B "$}N3DQkpF$`Sf0F)7AYH>guu"))
  | 1,15 => ((eval% B "&+^'u~uF;]`q&4zCXRR{.>>sj"),(eval% B "$>r)nh8GXkbz>cTDOWHiM?6bO"))
  | 1,16 => ((eval% B "$qI1NG>_)1:3mxsK}LG?S;V=Qo"),(eval% B "ntDCS>3DvaCt{Xws*#'6:?gd'"))
  | 1,17 => ((eval% B "$*D6&6EM`AFOjqjV]*`~?<{EEcR"),(eval% B "R7X/tvaM|Od)eh+$QyB>.E@K?I"))
  | 1,18 => ((eval% B "]WX.aw2SgA(9sT34b7le68BiB^2"),(eval% B "@O/zfgX#wbW{mqn*ilZ}As)ppC6"))
  | 1,19 => ((eval% B "DXq+xm@g3R#]6~='0%IHKtSs6+7Y"),(eval% B "5GF<9B3yciX<Q~W3_.N6S;iCHiT9"))
  | 1,20 => ((eval% B "6eCfCY<)8wpHHmO<FwL_<AEsjt6g#"),(eval% B ".[1feOk0{pgw$iA@9[[M4b~/l:?/t"))
  | 1,21 => ((eval% B ".n?V=`uZJnk_ndQa3$.~'$jW`c(S=R"),(eval% B "(UhP%T{jJPUmjprSmu42^2uH~ITJ`V"))
  | 1,22 => ((eval% B "(FMb0tAQYmEW$0i[(Tli7q2oSV0[HKh"),(eval% B "&31.F1Lq`1OmVk`y@P[M'T;+FzBG`@^"))
  | 1,23 => ((eval% B "%wR3?VF+39{twRl:@uw$i;mi~LkR(I0@"),(eval% B "$k+?SL)?n>_O#/$ACtfw0jCC`iu3delG"))
  | 1,24 => ((eval% B "$WPVG[ksFaO:2vM:sHbCHYd#]]c4u@RHH"),(eval% B "}xB</0m8:81<<aauxfqfhB8R+qf/x|@|"))
  | 1,25 => ((eval% B "pGD70ulJU2|(3dsw%NGSh~)KwVsWVh2OJ"),(eval% B "UK<#BN9{_]YXi;Y3*U4U`7^EGeNKD0Ka."))
  | 1,26 => ((eval% B "LHaz7&He]h0|~(X*vWpA}MOu<RB+j?37U0"),(eval% B "?MaxYe9s.mTs<vec&EJsee.JN&nf=mft=k"))
  | 1,27 => ((eval% B "9i<B:Fa2Q2iZl'uAz`y+CalR`j2|*@3b7ed"),(eval% B "3Dk]>VCa;.N_.%Ejn[sW&yATR_65Lt3YfQs"))
  | 2,0 => (545315917811036,37603)
  | 2,1 => (1049926964810829163094,16880179494609481686)
  | 2,2 => (415699705579281792588141,13744278114019702526506)
  | 2,3 => ((eval% B "'d{2gYM^c$BqG<"),5657030919745779445817771)
  | 2,4 => ((eval% B "/OEu<i;m=8pYY^1"),(eval% B "oye;^.}^RLzD'S"))
  | 2,5 => ((eval% B "98&#8;+_ChXVu~H|"),(eval% B "%1@Y/^6)uZcHDyuo"))
  | 2,6 => ((eval% B "H=U+'~q&gxZhDdbp3"),(eval% B "'eA8LbyyW9jYo'c1%"))
  | 2,7 => ((eval% B "_(eC:bl?Cu]F;k^<T5"),(eval% B ".<+QbbZE50JYJG.APY"))
  | 2,8 => ((eval% B "|yDeJs=qHB>^b|qUce$"),(eval% B "5]2KvV?iF=')g=cS>@q"))
  | 2,9 => ((eval% B "$J.sG9%$Dy%Z*]HuIRB}I"),(eval% B "@j[EW4[L[zlm}'22qNGu"))
  | 2,10 => ((eval% B "$|XHz%~Q3nD%}gFSIyr3O~"),(eval% B "Pj$_.2XbA(dkjAdr;4NcE"))
  | 2,11 => ((eval% B "%`%8aE'sR}S:9mO%<SHF')@"),(eval% B "g_Xp@;BEtq[n;+V5[Z>FgX"))
  | 2,12 => ((eval% B "&Mkc1?_f+dl'3<akC0<vgTP5"),(eval% B "$(L)|vp}SzSU5Q^DG{Nd1#&d"))
  | 2,13 => ((eval% B "'Gl7s`8KSj0}T7.W7Fb]uqYQ9"),(eval% B "$N{rr7I)^&dHN3:Q*_6Ks)IKp"))
  | 2,14 => ((eval% B "(LX=%&1+%I[}gBPAq8{Ci{<Fj#"),(eval% B "$|n:d5o{fZH~6vI6p*=qS+4Whh"))
  | 2,15 => ((eval% B ")[>Ov7.R2i1u(v.1qIOy7r>xU[D"),(eval% B "%XC;a'^v)3yK3.OfABB0]dF@]RC"))
  | 2,16 => ((eval% B "*sd]q(NMoKzOm=s6B(:NlN]aC.A&"),(eval% B "&=c.G:.2Bz@cka'2iZ0m_^r?Fke("))
  | 2,17 => ((eval% B ".8@CIj@lzwmFnSAgS_{VdIS4=8Be}"),(eval% B "')cW=zqnCzwaaTr5/@<NR51*=LS%d"))
  | 2,18 => ((eval% B "/]C77{Ngl/@O$DYi_}(~'..2OR+OJ["),(eval% B "'{p=4q2Im)3s&6HM?d<)J(@n&isos/"))
  | 2,19 => ((eval% B "1(ttTIr8g19z^V.HO(pC&ZtW&'/5qF2"),(eval% B "(y>dJg+xnWcv*9G:My7<O5h&r^6{f_k"))
  | 2,20 => ((eval% B "2S{}Ea&dRVin%kg_dJfpPjX/t]JY+F^I"),(eval% B ")|}=UM/zTJa2fb#3n:W9AOE96uj1Z@j4"))
  | 2,21 => ((eval% B "3}]>SwdU`}}3mk?rJtWu1>7^{kc3_..g["),(eval% B "+)dkah1)_...#]<[{ic~S0h@bdp=NPI]l"))
  | 2,22 => ((eval% B "5J$*/[XvPq+AAhVn2:)(cbjbCXOCAy.1N)"),(eval% B ".85#+<$v'8?}kB{B%C}wGPB|QP$tF]qX59"))
  | 2,23 => ((eval% B "6mR>(0A(^3544t3U*D}&P`|e#y.1<+)M?OK"),(eval% B "/G3D&~bqr>t~W/R0tLlpc=zY`%s$7yT0Uir"))
  | 2,24 => ((eval% B "80k6'lWnEl$fJr7:._^@y1S4I?fSSP9;~NFN"),(eval% B "0WPvtFfiEWzBk$}XIXY+B:I}`x'i'jXZIx&Y"))
  | 2,25 => ((eval% B "9Gr`=]%ao62Q5SGHR0}O$99ed&(lHZTV_sc_<"),(eval% B "1i1d[[/82g%of`3cUITw*#2Oc8i1E4nEDO|O5"))
  | 2,26 => ((eval% B ":X;RAweKq}Ij(@V$/&j<]`82J~5[BcZo#TfOaN"),(eval% B "2yC7l#8AYEC1HA&=Ua3JW<zNy~=AiP(}74NK;I"))
  | 2,27 => ((eval% B ";b{8.9ee[50b.oA{qv_9_(TpQ;v#P2E9hL:?TiH"),(eval% B "4.b{.qk]lXg+rR_3`=zGe$Mt#%)SYFOVsEA<%)A"))
  | _,_ => (0,0)
def literalPrice (m : Bool) : Rates := fun k i =>
  let x := literal k.val i.val
  Load.unitCap k * (dyad (if m then x.1 else x.2) / (Event.width k:ℚ)^(i.val+1))
theorem meanLiteral : tableCost (literalPrice true) ≤ 28404/10^6 := by
  decide +kernel
theorem directLiteral : tableCost (literalPrice false) ≤ 13267/10^6 := by
  decide +kernel
#print axioms meanLiteral
#print axioms directLiteral
end
end Short2755.Primary.RootGame.Alias29.Reentry
