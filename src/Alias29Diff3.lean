import Mathlib.Tactic.Eval
import SearchDiffProposal2752
import ShrinkCostDiff2752
import Alias29SearchRows
namespace Alias29.SearchCost.T3

private def B (s : String) : Nat :=
  s.toList.foldl (fun a c => a * 89 + (let n := c.toNat; if n < 44 then n - 35 else if n < 92 then n - 37 else n - 38)) 0
open Alias29.SearchCost
set_option maxRecDepth 1000000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 100000
def tips := List.replicate 13 S
def v1 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 0 12 112 tips tips []
theorem lev1 : lev 18446798701602677395 0 12 tips tips v1 = true ∧ 112 < (full 200 v1).length := by decide +kernel
def v2 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 112 115 (full 200 v1) (full 200 v1) (ShrinkCostDiff2752.read 80 (eval% B "Bm)5i8Ma90jQ/Ja?ScYOhJ%b`v'_qc7U@Dq7MP)&8LrA<u@*$kv)y2q')PanO:vZS3ec9p2$wq@vVWdUk9=0;+p6Im^&'S1zjU)BEjmAp0'Asoiw=lRCVQ&r%=8}dR?]}q{gE;YC~Q02Pspce$y9({?3^<hu6v[s{rcz6Q{'~.3P7i0mcJw%E5R4xYTWy[sl~(1Vhpg>Q&srLTH35'6X]yP61KYq1B)5HJ^?tsu#TOb.DBd4Jt4Ai4MD@:%QxkG<$h3A'(yyTfI?RH~X'Pv3eNL>c5xzQ84yTAzP5`%.MY#^gb6dWY4&jS~2(T*r6/$=yT'$h]*/kP_a:2w~+o^dadpI0&uUrOX4q|7Sz./MM'#TXooj1$<|Wit[WWv2~AKAJ$=>jL&O2R2v80':i__7Y5}Few>Y6CaQrRK8GPF.oZEp7dX8bbTPk8Q%oJ(86Y6]LMHYINN(*~1T4s=&.Ee*IN].W%T4c<yo:Ozh:se=J9O.t0f7ZT>>FH{(ZaaRH099Qvwk[~1ock@^LJoV${n"))
theorem lev2 : lev 18446798701602677395 4 112 (full 200 v1) (full 200 v1) v2 = true ∧ 115 < (full 200 v2).length := by decide +kernel
def v3 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 115 134 (full 200 v2) (full 200 v2) (ShrinkCostDiff2752.read 80 (eval% B "YeC0myC^$&(r;RxlP(_^n>[FXRTt*`X$<*a*jrRS#I:;{ED0$X%NIa`pD%/uO*GRxH.CU=]E?O=V$4@I|7q6_<O<)r3wqR[/&5wvlsAQEr[n$}bS><(?>W:8d>vp@2]2%XV0$/bO{A5/<A_sqL.2G@v7Y]^4ZD`;J8?T/OyXyxkwx9_K9^(bfVV._{bY_w^j5oBlzrB>9I;W$Y3.Gm.@4EvtAxpT/}TxB=Kt)ua3a`7*[wg%]XrHeE@ELGNWD@Dyr$p2XR9P9z[PDmGtKm80X&Nda_6f+w2$]pRZ7QOHJVz0`t&Q{3+tmIG]sl3&v4*QnzkfO)u6f3/iD{vz0A+Q:0](P2o]ZAVcPM3JO8WC2lw]M]L[rRTK}%cM;QF]zc[<`(8?*XD#4.%}MV=GFu;(<ZzL6Fsw[a/BXsJ.BcR1*7+$tS*o?~^:|ml08d4|mAaGT?+.faK[{$f2A)d#]BT3bp3rBZV:$Ky8p[tAY^~wu2t_0nUnr3)2*M^f.XwhG5%LSJ^XyDSq`d*G{hOWxGeku':ZGg(Vbw"))
theorem lev3 : lev 18446798701602677395 4 115 (full 200 v2) (full 200 v2) v3 = true ∧ 134 < (full 200 v3).length := by decide +kernel
def v4 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 134 274 (full 200 v3) (full 200 v3) (ShrinkCostDiff2752.read 80 (eval% B ">%'#F^GHVgjzn/SsBC*9L_GKdXEU8``+)4.fSv^{'^Sd2I<n0vQ;2:zQtJf(mumBSRv2'pCqj:lUxKycdwvDEYh]{Be%Bg5jgkUd{.}zV@eA_.wbF.t>[XzQxNQ#O@N]..2dL*8*DB@s3'psmb*Ed|6}U#et^hoB|nbpN<AT4o3'[L1Bwh4PGkVIGQbQG2j3^tJnL/Q69)5m}(1Q9p=5%%Wc?_Kk]3ZYB+w{Iamro23[@eYblu/0q&P;@r%MRTzZNvD$`:'::}+o@u[^80z]hL&w&dx7h^IwE~h:q:}U:_S]mhSkRzVF'ukKAXCZabxN]:&hTbINgyX7]eKC|_D><DfljkU'[mIEZ<E_`1/?SxWa`sSOV2SD[5ZP9&kw>[/fZwW:HYSwabX6@]hwG@em&e[HEJfg$Wp'Y:}Gej6}rRig.l/@m$x3)?f=qDla`xxij*$/'|%pZ#{I_XAjW(mdMzfjHjSKP1:g[b2Hr<LOmb:sK5nSKGI~A{'Te0g2MYWQ*cMMpZR/CDsyXJ$#mAud|%)T[UgCQK{ij8%=mxa|"))
theorem lev4 : lev 18446798701602677395 4 134 (full 200 v3) (full 200 v3) v4 = true ∧ 274 < (full 200 v4).length := by decide +kernel
def v5 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 6 274 472 (full 200 v4) (full 200 v4) []
theorem lev5 : lev 18446798701602677395 6 274 (full 200 v4) (full 200 v4) v5 = true ∧ 543 < (full 200 v5).length := by decide +kernel
def v6 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 7 543 704 (full 200 v5) (full 200 v5) []
theorem lev6 : lev 18446798701602677395 7 543 (full 200 v5) (full 200 v5) v6 = true ∧ 1492 < (full 200 v6).length := by decide +kernel
def v7 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 8 1492 1030 (full 200 v6) (full 200 v6) []
theorem lev7 : lev 18446798701602677395 8 1492 (full 200 v6) (full 200 v6) v7 = true ∧ 7183 < (full 200 v7).length := by decide +kernel
def v8 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 0 12 115 tips tips []
theorem lev8 : lev 18446798701602677395 0 12 tips tips v8 = true ∧ 115 < (full 200 v8).length := by decide +kernel
def v9 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 115 134 (full 200 v2) (full 200 v8) (ShrinkCostDiff2752.read 80 (eval% B "$>qp~<^/Zm'VS|F=#4*:bYL@[m0`V3uFrJ.UH=EdWUzh5@U[S7IP9h2f2~D`^E?{r7NgnC;>%I[l[*?L.[FM[J8j6QX[91n.6W0Q57Hkz^))csNaf@Fhfg+?[*7av:GeK~A*`6L4ex=j7OD'RtKYT9pA1cRV%$J9o/.IBlOn?F^D<#l<`??0|8??~hXW[K++anI`fK5]I'2:89`Y_c}7;Hq33qN`L2q%vdg_@0^Q3;]Ex#z)/1aE8/N+0zL7[s}8e`jRb@:)e~7JDAiP;si4)E*5?BW*KykepA4?fdWV*5QFJE:YPeKHgWB_sUsX%(77c.}Dxdwdcv28EK5XBJ%9m<Od.STp;y<52dTVIyTX`T&ECx(5_=X(nQ0Q&Rf_8w/5c?soLcbZ9wRPJSzf+8IU%=v+n>|'>NJLGqM$04X)q'1F6Q`j<gBFdnJrH<3}}~tT$hYlQGOx`}WIR^EfbuV[Xt'>Obqv5|HpeD'%O'0yYxpMvI6be/ycg)TGA@BkPjFS0{{m;mzx&]MEv@@0e2aGX0}3gCc"))
theorem lev9 : lev 18446798701602677395 4 115 (full 200 v2) (full 200 v8) v9 = true ∧ 134 < (full 200 v9).length := by decide +kernel
def v10 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 134 274 (full 200 v3) (full 200 v9) (ShrinkCostDiff2752.read 80 (eval% B "(OJ4&{VZ/PdfLG=.:Ee<Rc'&i0>zY.L@CLN(N@UM/TA.ei3)dxuDQqB&bcp>KFJ[Y;?5'<ZrdS|Y]tPF=7]m4?n=Zq`}HJ4x([Y+X|d2'xR#zsvJieK;zpv?wth@u`a)M=*DaN>T(K`$*NJM5}VnDu)+d]MCn')yAa~5rU[$vT_9N}kFM16gx+:V#EQD~h<p8z7m}<Pu6}~qjd1tDn~rvF:q@*q33~WT<n}RGF`vH0LS4qS./P]]UB%tBV|7_oht?{YD<M)(/simi.louLDyTHP`GBN+|~UdtN}b.l.5>~4zJa`dRAXb$D8'tG+jhd{[IJ?h#(Z$*^2i)TMHjaB%Z:G>t0_H.m*c{LL|St6h_nU]y$+|IDswv8&~qiwI;OYJ~wc+Ockn%8_Dug2;j`T9OjwHy542W;=(Y8dG+bn3VNNH{y#Z5c<]g}Ji[AfF}r/ko|+gXqyoUJ./#E2PV:_`cM=WT[emL(u~db<y=8WB*dfRm*RaUkLLXLRtz8ek'S5[RZ8sa~mYX2QNN`5Vfw1gy/m;GwX?r@K/<zw'S2"))
theorem lev10 : lev 18446798701602677395 4 134 (full 200 v3) (full 200 v9) v10 = true ∧ 274 < (full 200 v10).length := by decide +kernel
def v11 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 6 274 472 (full 200 v4) (full 200 v10) []
theorem lev11 : lev 18446798701602677395 6 274 (full 200 v4) (full 200 v10) v11 = true ∧ 543 < (full 200 v11).length := by decide +kernel
def v12 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 115 134 (full 200 v8) (full 200 v8) (ShrinkCostDiff2752.read 80 (eval% B "C(]Hemkmt`ON0>2B*YQK{.TAVfbv[Rzuygp_i#nRDt65:X%X}SLr>Ul:}[7O'(^'2+QyTf2%^L[5>OoM`AlfkN8JHp4:Clo%`mLf+Ny{dfLVYY79~ei5[PwP1Tza_QcyFOn2Xnc{D}a)J[E7HAAiWvCK]&]PbPefnnPxz<Yv96SP+S(ja'6nvo<EkXJaY$L<Sk]NB;09fUHM:N32C;xcJtjT/.92W|vI2cZt{f7tZ_?Qoe>)&C?xu+TSuu%7MN4lxnR^gQ2{;u@`52j<Kfl[1AmYOxu]Fq]t)5F_JLf%?(gpJ]j@v<sS&`>=<m@R'^Anrbu=TiwN{=5=H$&Bg#L#@Ukq;'=~[6Vz}+Z|gMyR#]:`[uc_ghByzuXU:Kp.Q^L#Cy[vd1[uebVbT]jxLy66>zFCI/3TExXIry}nmE$M~'HSTJgxZ9#N;3J*Do0<EG0.E~6&Y0cFQ+^MB:u>[L2(u|Hu.&6**P'ur)y@L_Hjsa'+7}?e+ojZ)bO?IwB_MTf8Nhz](cJZv#.c`?I`@y2"))
theorem lev12 : lev 18446798701602677395 4 115 (full 200 v8) (full 200 v8) v12 = true ∧ 134 < (full 200 v12).length := by decide +kernel
def v13 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 4 134 274 (full 200 v12) (full 200 v12) (ShrinkCostDiff2752.read 80 (eval% B "XfWWtG0IlO8+#dVuzjD}ZAzB:B&dA>umTb3yE`V>.ptT{+G}[Cu|`zQa9IU~6C%Y&?BPrt?2PKyhx;u9L'WGG)+|9?X`SFe;xL`BqE*}SxWq:~D}AzMvDM4j4A8dYi9rx`CF/?ux_IU1;VqRFybQv{JD'QD/N:hP*?Jt4T2yX~n9Q4b7R9LeG=ga6YdsBd'TvsKj&6n$tq;zI6N)Z2rj:Nq{Z.xq%{`4e<1l~59k|AWMc=W2I_/L7(>Wp2>E.mI4pA3@nmVNYctWdf_Sz'Vzv?=D23GTG)wc@WbpD+vtMJZ~Ud]Eil~2~GB{=($'(DP^kI;NO6^U'VS&bX^0lHE>uw17ZWO.qTftRmoJ#b0j9GN~JjTUh(q1xRl2W+p(nZ=n#{hGfUiOm5:x+L=]9V+|Rc;Go?dVq%9L@]S1nW?8HAVlp1((U7}`}`_coB_5L<l=#7Ev#TY9^X@rxB1=2Ky%}|4YfUJ%Ubg9NU@KD[{13E'2#to)>W&(<kIj9vRsH.AKSL>@Ir#0Dnn(9Yk)nvDdc4LLlVT1NS"))
theorem lev13 : lev 18446798701602677395 4 134 (full 200 v12) (full 200 v12) v13 = true ∧ 274 < (full 200 v13).length := by decide +kernel
def v14 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 6 274 472 (full 200 v13) (full 200 v13) []
theorem lev14 : lev 18446798701602677395 6 274 (full 200 v13) (full 200 v13) v14 = true ∧ 543 < (full 200 v14).length := by decide +kernel
def v15 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 7 543 704 (full 200 v11) (full 200 v14) []
theorem lev15 : lev 18446798701602677395 7 543 (full 200 v11) (full 200 v14) v15 = true ∧ 1492 < (full 200 v15).length := by decide +kernel
def v16 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 7 543 704 (full 200 v14) (full 200 v14) []
theorem lev16 : lev 18446798701602677395 7 543 (full 200 v14) (full 200 v14) v16 = true ∧ 1492 < (full 200 v16).length := by decide +kernel
def v17 : List Nat := eval% SearchDiffProposal2752.level 18446798701602677395 8 1492 1030 (full 200 v15) (full 200 v16) []
theorem lev17 : lev 18446798701602677395 8 1492 (full 200 v15) (full 200 v16) v17 = true ∧ 7183 < (full 200 v17).length := by decide +kernel
theorem root : rt 18446798701602677395 19 7183 (full 200 v7) (full 200 v17) 19164376260842254433 = true := by decide +kernel
theorem fee : (19164376260842254433+1)*10^10 ≤ pwL 18446798701602677371 16 12888 * 10000000000 := by decide +kernel
#print axioms lev1
#print axioms lev2
#print axioms lev3
#print axioms lev4
#print axioms lev5
#print axioms lev6
#print axioms lev7
#print axioms lev8
#print axioms lev9
#print axioms lev10
#print axioms lev11
#print axioms lev12
#print axioms lev13
#print axioms lev14
#print axioms lev15
#print axioms lev16
#print axioms lev17
#print axioms root
#print axioms fee
end Alias29.SearchCost.T3
