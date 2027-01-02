import Mathlib.Tactic.Eval
import Uniform2752LargePortTotals
import Uniform2752MarkedSweep
import Amount

/-!
# Directed sweep budgets for the 78 live rows

Regenerate with `python3 -IB generators/large_sweep_budget.py`. The input is
the directed recurrence in docs/reduction/scripts/Uniform2754WorkerThreeEarlySweep.py
and its imported books and rates. Each numerator excludes the spill.
The kernel checks the entire row budget. The comparison between the
retained event and its numerator is a separate probability estimate.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort

private def B (s : String) : Nat :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0
open Finset
open _root_.Short2755.Primary.Grid.Join.CoverageSplit.Rare (fast fastEq)
noncomputable section

private def sweepNumerators : List (List ℕ) := [
  [(eval% B ";&'{v>eH_F47}3URiSJ2z]t{g]3#_HB)V&7|QLqM;lqB"),
   (eval% B "*Y3/[<w5f){Me;1*QFlTox|B7:(*jxV@x<s}M;%pUaX|s"),
   (eval% B "%QT5;|Ijt3Q+w{)RIiG{mIi;[W@5r8]G*tDW`IoSTnQlQK"),
   (eval% B "tCE1RNpw&irBAXpolY>b5+R7R@H|oL<:s>^o@M||'m#ZKs"),
   (eval% B "C_Mc;uu*;2)(~]k[9{jd/nE|I}|$EbPRoH0fq5L*~PQKH{k"),
   (eval% B "0T$E5i3'l'y(QHFKxga:n7cg=j5*X%ffL70CdHg'[U[KbugT"),
   (eval% B "'f3wP[Y}VD{x/>%dNJ185NGVhKY8f$(@.m'f<|;F14'='%{6%"),
   (eval% B "%$wIT}%b:xciO;DrKp2&d%2=5luG`p3J{3Dv@GWD0>R6+UOO7x"),
   (eval% B "vS92n^F9xvp=We)8sv%fci'*{C`SQy2xIs{*7NV}eD0W28u@=9"),
   (eval% B "K~RLM9zb^'MLkjoF^r{u8EH4iEsM#.TV?N?T#}s8<=N;kxnddI0"),
   (eval% B "91(@SkcX60)bz9&mH8Z/:Wb>x/)=Rb/l_BCvmR@[#{orG*GQ+b6c"),
   (eval% B "1;oh{G8|yOX]}%Z4d[LE~22XU?+G=:Kz2$O;nPuQMAFGkqU}%*A3Z"),
   (eval% B "*ssuPvI_;T#$Y*w>JM_(|e#An<Hf.tbgrI6bsK`0MIdLOfTkz#RCN)"),
   (eval% B "(QvBjjT7vwftSlN02uR2w[K=8Adu2g2h*C}Y^<')%l}C@H>)TQ%/S{&"),
   (eval% B "'p#1QUGEQfeHHiw}3ot''(s'jJ[IQ7x%6GpuyY}a4`6]nJ8@3p)2fIlY"),
   (eval% B "'d<IN4u.oMP;wKv39Oa*M|2p3iIC]lSDDm3yauC.=%90|%BFwM~x~xpCc"),
   (eval% B "&?6YZlOLBp@fkH%d}ufIu.[6eALj(x|aaAC6F^O&/|cB;/D2fW{C_5Wx%R"),
   (eval% B "%F*Rq39>}7=_/G<_kRUaV.bsIuK8xjCk^rNP2?#AVP*m)#Ed4>OuZVWzx;q"),
   (eval% B "$fT2W^l>*PL<NOp|j`/Q4+F?wP42**VDgXZn4sT(2%e;SE0H>?GV~t:5Ej7<"),
   (eval% B "$Ode0ozDMQPBDH:]HU5>`oQ_k'{;;B3AElM?pu<2x=>0r?4Aj89%JP?Qiz%uA"),
   (eval% B "$I@(i>0I3bgRa2lhjsB~{OI(#&2*bvoK}euUN#%gTGar(jCTI'Qbwa?6B`}7EC"),
   (eval% B "$)5/)h>GD`QWBC2iNTs'TXW`lgJRv1SS<8$ZO>lL){*XO]~W8W?.NCEB;f<}F2{"),
   (eval% B "Ypi33[Zi5lhY3AFe8_.Uoy'xU'0}K//DoHJ{~3u4rd7+'yrHW|#8;hR~A5%7U0i")],
  [(eval% B "0./sZccKuBA${KYpI?nvTr|A[00=O6R5fYVi.}`&%f#Shv1c(Am"),
   (eval% B "*Kim`UP:|+N5Ebt=4HHD.AdTALC0DCciB)Lki<YQC|b;VU;uAZJ6"),
   (eval% B "(52bGCBhcA^11u2T~fbG?q]Cj8>JcYEmXT:??&fW?=kT^%T9T@J1M"),
   (eval% B "&_V]jMq6=8x4@pLU3ubX>OjU|Q=0crXwks7UF2)NVZ_B(3ekA_f5M^"),
   (eval% B "%iN&p5/gDCq^=TR0(Yq_NzD0]B=m(0@]3jMo+{ko1gg[D+MV&k:^:a#"),
   (eval% B "%2:V}0ur:x~cZTt/@/Rgpleu}+N_`[MZbLZ$Z'#YL?CWVL_`hO(c#MYZ"),
   (eval% B "$maQ81Mw::TM+i.^Ct7zo<@x%FlO=d@T{?dP(CCA|@`2DkS~*/C+#d+J@"),
   (eval% B "$OX|:1ce0^|D2osWv/yhT5bDH(yBc`Tb9%Ll[MVWJUDvw1csrQ]v7|=lzb"),
   (eval% B "$?X=AdaK_v${qB1`v)usx'iNG(aGqp5?xTHNt^qsLI^zL$&0c<+0769]tO1"),
   (eval% B "$@C_z.}SBAe(}+N1g''7+LNaJ)<obP4'O:hR.gw<J_=m_LyACQwV&K#u&#*A"),
   (eval% B "$?wF9+8}axB*%'HXf(8%<}9_BjA0RJ80~C~5cwK<WiFfIVBcfCWT6:*f9|z@M"),
   (eval% B "$Nf]wRCoh4oYy]2WMcroMjl{qQD'DDo8R0zRki8+Hc]^wS#24b'q`KJv5qZFIH"),
   (eval% B "%$0d(|:v(GgUpZBUdj}E2UT3beETQ$RTU%kasLCFuSt]Tjj$MZmPd>Q{weO4M(q"),
   (eval% B "%t#c<cR%Ps/DG^$X5uG(M2$(_[H:s:0W^In'k$P(T27eD.</YR_NcC3PByXvTwuq"),
   (eval% B "'jnHSD*%>#Lw^OYd=({i+MT4n<cu>g='>}CpgiyquVMjf'FkjfnU'yyNGP+s+S3ju"),
   (eval% B "+ny6=yuA0*X>EHi@R5>s%GS%/:Q|WLBmw%*d`]^mkW'hDfN*&t0?(n5ec@^sG.Lyc$"),
   (eval% B "1s^*g/2R)ys.0*cy#YO~.d_Ps^_1A8DOA+UgpKKRGyT~yCLx=z.k5NKj>BGt]4&j|Lr"),
   (eval% B "9@t:c/XRjq$)F:B_$rv`&|qcu#sF%5:B`'@^;UUrEa]NVfbS7w$VQ~>C2LBv_Wj0$VaS"),
   (eval% B "C7|h?{{<l^7J=WF:B+Gxg]3$vp]lE#D=/c;1.U^<Ia}`uZ0PhgcdB)E~})s;g~.<Q.)ZC"),
   (eval% B "Yr|m:(kp+5L?1y('xX%u3;T8UL{uu(}+tB%cU{&3qAlQvZ)9EjrZ#{Uar^vS_T$=%JG/DY"),
   (eval% B "$6NR?w@d`Y7Vmaw4t?ksCcmN@nZfXEO@)Q?Pa$HKHq{Wr{u}27ZQ6$iQ+@Ik{O8V@b^3W5sL"),
   (eval% B "%A^uZFAUQ=2]K[;zOiC(<^r#=6RY`~[xs.d/rxPRFoR(OU(jM~LHae:nWk0x5bG%Gg@;Kc|=8"),
   (eval% B "&f(K~eqfP~V75[o2K)HKAJ]mtF:&FUV_g)=WMFfJaLy{^XJJl1[o'BpLd:i=r5Y^9np}g$kvgG"),
   (eval% B "'Zu>sQzgh]OFFbeFy;Z_2|ggki<{BSo?@o'Yj)&[xV`p4Vk^3oqxC$iWrkqGmd=Oe#x:36CCb^h"),
   (eval% B "'J~s7+Z3y;FH@e3#n{vuiTjfdg[Z$xh;xe~b+FcLUz&h(EXP5k8<<sk]%bn`n<gX'?o}*$Vp8~p&"),
   (eval% B "&s8=rb|N`5;91;Gh(##%pEuRuo?j[/wiz<mfw*<(2<P6OfRFQOP;w?R.T9Td1Kt.CTdroy|wpWT8/"),
   (eval% B "%Z]3ZPmS]4@>C;VfKs@Q?VPXnZ#5+RAJDX(JaTG}.G>@I's'hHr|umw<~ucvLPi=zyVZQBAv:gr}]>")],
  [(eval% B "'rB#8Q(t|QMX7Yy2x5|[#RLd$0%eR3<)@pREftPa&z|EUsflGo>Ib5Ezwx"),
   (eval% B ")BUbzj]+Gevs7fpi)lweUP#uSsl?AHOE}t;4Xk+(B?K)YuCh4(|R+147:vh"),
   (eval% B "+kMd2=(~NBZBNh$5L3C{WRZDKd&U1.}mR@t;ihY$e`N9k>9@SJQQt*]pjQ]("),
   (eval% B "13jhAFgJk%F[s0Ms?6E_{ReMOJr':S_Jo2WCix+$9An@Ly>kUOzyzN^p=(7kE"),
   (eval% B "7E<$[%$y^<pXKRs#WWyh%Z1>TIgI&Jvuh'>Qh&kYsLBFq=eS+trB{:J8k)`OtS"),
   (eval% B "A;GKd`p/c9DW5M9CM__0iE9j+P<2N7;*qM@m1MstMbkNW4;Mp@|+<u&g/mB')^|"),
   (eval% B "UX/#_f:5/XLup`=BfTc+|LzPZNA|]Dsn4V%{|8Db0X0chGI}xil~[&m*IzZHIH/H"),
   (eval% B "t8&ma<G1wXbf['P?XfZ]^]l`XAYq7?T1T3AcMeGl9re:KQR^*j8A*s9CCP`9IYt7;"),
   (eval% B "$K8KlGk(|4CltY]z0jh+<5q;MEh>mT|xsBQctcv`UNVUta+^dPMP$YIS%JMOO$B+:q;"),
   (eval% B "%ql/[%:f;9]qv|3/E5ED7<;=BMNVa+u7n$+ZWdPo>EE.1?[ycRr|^m(yf|p6:GL}cP'v"),
   (eval% B "(rB$Pk$1zhYj.v6o:Yzxso|*El8TO:j0He9Yd]#OJ8k**{86%HV<+Q{j9[p'}1'_`sxtb"),
   (eval% B "1_9>Na/Klo}:>QhPz9f@2j:fB(3novv%8P*rd}tYH*gsu{'zF>`Dxd(NBkYaC{:@q=Oe'x"),
   (eval% B "D=Zy?jY8aC`/^<xbiSC7c@AY9~=+e2dJdw~BZb*Jxsm8<H`JsgBvSk/$g<34{L'11e8*Ror"),
   (eval% B "$'a@<r?[JrhFn_DEHh}{N`z(ddGf;iSIg6dfLyLguTxr%GJR[+%{*Z'o$UX5MVUxN3dc5;snU"),
   (eval% B "&Hq;rzt|==Jf#b6Yd|_w;YOK}YmtyHnq4v1:HnE+rp9(EgK1cSY`4>OZx(yL9_Y?+dZG/lMURl"),
   (eval% B "3sjIB{X6WySb}bU(o@#pPbg`'sv_8<?R`)6ohIfF].B.ygWz&F&k5u0[qT@}?txoKaxQO?/n8ym"),
   (eval% B "MBl61*qym+3dH'IM0ir*h2:A0m9u2R~~_{8=dW@4cb/O79j?:h2YGS';W358rIl@+%9>4@2z6N_["),
   (eval% B "$]3e/O;BCZXcX`8bJkE$r>*fGcL/+kXfkf%B0T6Z0n6'ez0jp{:fxH=cu0s$za'<(2ZC?%Of4gtTot"),
   (eval% B "(':>5bJ7^aG_^bDQv&&(Z&im#mx?kw3ess<%}81K]hK{MIU*JZ&s%TO$0Y$m.r#*([Y]B'KPf1m4[bj"),
   (eval% B "6k|<5OnTsBCrL9hT~dS{|Lu5T7+B+A&I_lBKh8uH<Ft{WAVD~S`Vm@4J8#&_3:{O~>N's<58yU=^q:cb"),
   (eval% B "m*lFV8|4KSut.E}#r@E.qdo|6f}j<HuZ.IZ=i(KeLt0A%OAOq9jR<1_Qz;.YPxA$au?c.<6F;Z];wwPzL"),
   (eval% B "&nV2b`M:f`fL`<|5O~k(:ZeC^@~YkgJI`g'h~|jl(Q^0Ky?O$Cyt#kYz%;LR%G'p;Z0yg:{)2i#X7^}1K`l"),
   (eval% B "5blgtRmnW.;^(N:N]]&o{$IxUgH&*]PAUddf(>AhAg7BuAgXSsh^3`l3Rqy0hwH;sR{9CpMP~WIdWE@jh*xU"),
   (eval% B "SCzA1gWWsDY*De;cJ:$1u<?/4`~|w0@uZb91LQY.]5TqA25`?<_qukL717Zk~33u1;V.G(Znp9{]Xgg:h;y[W"),
   (eval% B "$8C?J6AsY9P:i3lPOsz/qk2.s+0?zx6ocjh?lWnQn.XR<nw2Y@|UU$fso5]Z?|<`T_D]+&|G=@)n{6%^e#T[x/%"),
   (eval% B "$s@Q9t/'r[l&>AQ$6ITQ4>+eDV$00lc}gh(4YZ~Ri(qC11z(ya4KUlb&)TC`7^PJy9WZ4gzt$eAlxqL$QE:'KL{L"),
   (eval% B "&:y:UhTKtPw@[ZaD9Ga+Z@gZk_#KG2}W1wn+&*)hhR}ik/kC6OIW<QU}Lz5V3$pbn9:3Ym.=IkdEO';k(E$/R&oNC"),
   (eval% B "'4b^YSmo}rwV]$DAf&.MURx?aHSuHTUw3DsOjlG)Ap;z.os0e`%`O)u40KNeM6lM<=XJoU;Ea'PH&k=/q~o8Ki1t//")]]

def sweepBound (k : Fin 3) (q : ℕ) : ℚ :=
  let n := (sweepNumerators.getD k.val []).getD (q-46) 0
  (n : ℚ) / ((2^176 * (16 * 2^k.val)^q : ℕ) : ℚ)

private def fastCharge (k : Fin 3) (q : ℕ) : ℚ :=
  let u := MiddleBand.width k
  (fast q 30 : ℚ) / u^30 + (fast q 16 : ℚ) / (16*u)^16 +
    10 * fast q 13 / (2048 : ℚ)^13 + 11 * fast q 15 / (1024 : ℚ)^15

private theorem charge_eq (k : Fin 3) (q : ℕ) :
    MiddleBand.sweepCharge k q = fastCharge k q := by
  unfold MiddleBand.sweepCharge fastCharge
  simp_rw [fastEq]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem checked : ∀ k : Fin 3, ∀ i : Fin 28, 46+i.val < edgeCut k →
    W k (46+i.val) * (fastCharge k (46+i.val) + sweepBound k (46+i.val)) ≤
      sweepTicks k (46+i.val) := by
  decide +kernel

theorem sweep_budget (k : Fin 3) (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut k) :
    W k q * (MiddleBand.sweepCharge k q + sweepBound k q) ≤ sweepTicks k q := by
  have top : ∀ j : Fin 3, edgeCut j ≤ 74 := by decide +kernel
  let i : Fin 28 := ⟨q-46,by have := top k; omega⟩
  have eq : 46+i.val = q := Nat.add_sub_of_le lo
  rw [charge_eq]
  simpa only [eq] using checked k i (by rw [eq]; exact hi)

#print axioms sweep_budget
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
