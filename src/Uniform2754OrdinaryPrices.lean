import Mathlib.Tactic.Eval
import Alias29FifthPrices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
private def d89 (s : String) : ℕ :=
  s.foldl (fun a c => let v := c.toNat; a * 89 + (if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38)) 0
private def decL (s : String) : List ℕ := (s.splitOn ",").map d89
private def shortNumT : List ℕ := eval% decL "(,$$4dzN_FZ,4)hJ:.iUt,$8~%R=%h5@,)1tc<BwvKm,=Sf)EV/9)o,yWOG`:T&$g,%pR:_hF.5OW,*v98ew}z}B',99+vTAPS?p{,V.+XRd]fdn7,$<zm<otPsI)L,%oLVj+raa{^g,)+fomd0R`lyB,1nr[q~cqz|5{,??RynulikzcU,Y?yI)Z`TK&px,$32]++}YY^bK7,%:^ok/YJ=A)L6,'@J4pHWy6ZJ4o,+N/h+xB8pI);|,5b?Apq.2AM|4A,GW2+9$Y(V}do8,njUs&/[qxGPKm,$g9jcjz6B(^YTb,&_;iZqc'QZe*wg,&,=QSw?Ls:,&n/iP'<Aj,?L>6.}/k&,$L{Bn)kj.F,(`cYvTp(>Y,7zu>9YWKOL,^NB:9WSW&y,$hG8[q1H'*X,'Jhf7fgsPBi,/_W:ETp1byL,=@;O(c`/TOz,ZhnKDtdEVlh,$?B$]7;fW8dl,%e4Op.AshdXF,(TQButh4[;*C,/znH[7L9..YW,:R#}u|>#0]8[,NKXp>eAg:?0*,u2dq)99p0%J3,$gYNsl*l{*4Zl,&HY$xq)2W5ErB,*#hE8d#@$v4>1,3ZH|rO6g`$IdY,ChV;D0d(W$oe.,ea*]NX}2n+nC$,&,+IN0}+l_,$6+Wq969b,*sno0fC#k,J6|Hx*JoR,$Z&[.=6QXm,(;X~XZ9TR/,4L4>#8$Y`l,O%SOup?:$Y,$5USY#VdTI',%p2PNVb;e6$,)K)NMk;_'Xu,31zU.HV36fB,C99oWA)0J08,e#zKka$Eg>q,$LFr+RPQBT2`,%qT@~EOYe1d3,(X{@=yeB{bOX,/hN2.g)Gz:Ib,9RaH(}n|5wF),M.n<RJ]6?Yp2,ti^`Ghkigk'c,$pcF=j^LW8s#e,&qoO`jKlm{Cxc,+6tbnQxJU*8k[,6(R7wTi;JmG7u"
private def longNumT : List ℕ := eval% decL ",,,,,,,*f`k+~ym,$UGd('n8z,3j~69ZR_$,$0`GW[i}%],)0JomD;55|,@sgl*(+S<(,$<F*=@{?3p],'Hy4/&1Uu[o,3(nLm{e78);,No>#wsVlMo),$AU?E]zgpHu6,&P4XTwN1^cA1,+k|Ox+k}5ZE|,:?bG7V@H4<g{,VZboUc_t1eHj,$<e[JBsy+=1^=,%j}jLvzNIM(KF,(ySzEz3;b6/G;,1NbQ[hGo#oJ67,,,,,,,,$K2SBDRZ,>QNVVPC2,%iJvmt%41,7w(dL;8PJ,$3%q^d5{J%,(>'n]j&7X#,:E9O_a|>NP,q>pKipu}[d,%g^O4>]zm=t,+:'ahoa<I(w,<Lr`aOwwmFg,dWh4Xooa.0m,$lg%zZg]lq1l,'Ig6D8dG^&_i,/IDr&FM*hN.y,<zRH#J3h;_y{,Z/?hcy|l_?&w,$?3IgunlLvBi{,%hz?Is%JP1=%c,,,,,,,,N>m5um/,+O[(I2;#,yj<Tjd`A,)UuN29*+?,ICs[u]gCF,$tfv8s>D@z,*eHBg{G(=*,@r$xMQJ#&t,$%^Gcl{_Gj',&3F)w|Hiz{#,.2U:|aqxh(),=iQOdcdW3U1,fC8~yCReUd8,$mSmUM7J284{,'AAis4nM3&^E,/&_Kan#Heb[>,;W~=T$Y{OFKT,VIvxe|(YYYcZ,$6>RqDoW10`X?"
private def gapNumT : List ℕ := eval% decL "9X@Z+),'I5KzBd,YQ2K|+:,'Xf$[+A/,Af;BLh4F,%'6^<N<8%,1B&Rb27^2,[E2OC3VL(,%[^[hF<Ru9,./C1?Sd+1z,<%5J}W3]dJ,`m:P?%zl#k,$eb>9>jFoy),'ilGF?'2Knl,2O4s?WH`B;*,LcfOM.(`6Zc,$A^)dYWT0Z7#,&~FR]Ejy~rEn,1?%;.p2DYZ%G,JOc$U=PMxBnn,$Ep7[7`ufnpPz,'r%Evd>Q5[%>B,8bhyb/Fwv/Z>),o>j3+et=dq.:v,&%/dyyKyy46Q*G,0MZ:L>K<ijWnO7,)%f0<O,$5#Y6Cc,1|U5mx@,$+xJ&wvS,)P&~tT28,L$)Y)t4H,%Ww<9'Bx8,08cKIr{a~,Ra~QQv7Vy,$xuUat)?p=,(/3TLN]_4_,1Bf$A$zhry,C<H]jeTjd?,v>ja353_p:,%Mh[eFp)7>b,*#Cmet9o.:C,91(v)*.e#^I,a1R/*U2WA$p,$}yZdrzrOcTm,(}'daD)X$.)K,7xN/wJnV$A0b,gfh_?jx5b`J(,%s7xKmJ~CqI@y,/LYc&=JD%^hU},JPA6EwTE6W<04,$VA864?f`Ck^zy,&~}J;?,c0n4`I,)^G{H$q,T|(r?_S,%uD/wpK#,4viBHWA.,|C.#{ifx,'1UN`axPh,4qrb1T7'9,boSN|K1Rj,$qL4hOMQQ7,':ITyNhTNX,.w*3O@qbse,=s.nV#a_CN,fWJL8b`jFT,$|_ior6(CDw,(MSB{D5|]3j,4NjZojz}Dum,Q`AX@W'I|Ng,$Mry2lFv5ImP,'PTOeZ[xq9jh,44:bcW~z8.+R,^'B`.N.Y'tw[,%:}<.e5rESHd5,*~D*UeAJL&i_Q,B<[qb#1gls/R$"
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def shortNum (k q : ℕ) : ℕ :=
  if k < 3 ∧ 3 ≤ q ∧ q ≤ 28 then shortNumT.getD (k * 26 + (q - 3)) 0 else 0

def longNum (k q : ℕ) : ℕ :=
  if k < 3 ∧ 3 ≤ q ∧ q ≤ 28 then longNumT.getD (k * 26 + (q - 3)) 0 else 0

def gapNum (k q : ℕ) : ℕ :=
  if k < 3 ∧ 3 ≤ q ∧ q ≤ 28 then gapNumT.getD (k * 26 + (q - 3)) 0 else 0

def edgeNum (k q : ℕ) : ℕ :=
  if q < 3 then 0 else fifthOrdinaryNum k q + 3 - (shortNum k q + longNum k q + gapNum k q)

def quote (x : ℕ → ℕ → ℕ) : Rates := fun k i =>
  Load.unitCap k * dyad (x k.val (i.val+1))

def quoted : Rates := fun k i =>
  quote shortNum k i + quote longNum k i + quote gapNum k i + quote edgeNum k i

theorem total : tableCost quoted ≤ 261270 / 10^8 := by decide +kernel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
