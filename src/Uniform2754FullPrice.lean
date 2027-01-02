import Mathlib.Tactic.Eval
import Alias29CostTight
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
private def d89 (s : String) : ℕ :=
  s.foldl (fun a c => let v := c.toNat; a * 89 + (if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38)) 0
private def decP (s : String) : List (ℕ × ℕ) :=
  let rec go : List String → List (ℕ × ℕ)
    | a :: b :: t => (d89 a, d89 b) :: go t
    | _ => []
  go (s.splitOn ",")
private def fullEarlyTab : List (ℕ × ℕ) := eval% decP "1B;o68'9,'hR,?lfX[W1DlXs,T[`=S4VH4e,DY]_)7{:qGPB,$ERumM9*Wuuu,<%a3QRyU>eiup,$`~TzWGx4_Lvj,27$xwK`(q?lJr7,$FT|c0Un30P9OF,)R7P%6~9R.Q}=X^,ui{bCCy&2m@Li1,%t^axMJxVXLehSwm,Q)E#lA6yV97{Bq^,$4vhTJ+nY{CERpdSM,:ZtMmtC{nVXJ@.6Q,M:)iea|V=f5~<XI[K,.^|8PAk]%ONf`fKKG,3_uu#N+d5eMJn=Krmb,&~UVNWs&LhT%?<f?AT,(.V83{dns[%2c=Sk)$z,$Vf@0;Esw3k>1x/8(?m,$ed(`FI=})|*&2J9e8rj,XM]OCO+}3K_aUZUREh`,VbACOd'=O*mkTV.5Y):e,7>i#T}7v?X#'nLI|Bv1p,4e^uttXguM{<v9)Bz^O?[,)<J;A4&XS~M23s1V<auv>,'q]lU+t|Gw~W'AR3z_$C{F,%)gH0Yq3JPpE5<taCaD^j=,$N@(HElx3LJ~zfn]OIVGefO,aP`R}MWh]INBVP'0P~:b(*,KX)Qb:(tO{8/2Nvk|Pb=2Rk,7bvHPKpn~b2J0MVEg3Br>?9,08e|K@_Ro&}om$&DtAj|nn6^,(g|nEzOv0p9w2y9yn#'29DGs,&8.B7>eX9)EfmA:W4c_5wm`wT,$g'+JD7d#/N'?UWzOvkJ5on(v,vtD8yu~44A`3@ti_0twjTD0b2,RcZMJA$DsO5LHADi;H~5]=&*Y,;[fb7O>i'5r;40:u4UPmc(+hG2,2FGw708DaYNJ|Wy};QBd0]Xorp,)=/Q6vfmIMVW<Hq6:cN;=O(``x',&t.$|JdW5ty~#~i^wPo3<a`qn^s,$f|YLN?$i~:O*Jrg{WzC&X$:B5l.,$/P:]U9*45B/HzkEq.QfiX9+TWCi,OJo49#lVbVRv4sg7u|6FO=0c/(hl,A`&7kQ}280kTm;a0JR0<boz5_;aB,0frS+]~=p(xthqn}+uZ}iGq}HF[&],+>L{Yd}@F2[t(dYElmSv_v)80HoOW,&='NsFWVmBe=`[Rh&>3WfB^.otFDa',%J;:d?4dmvNbE'TME$N6YpAcf6$SR6,x=kkTl@<y<DRG'2O5XCShSx*EP7t?^,ee&lS.so`a'8N(>>n:3k`{U4}4%LFH,<cdk_qmtmc(8?ToYdtiZAS7j^L/])zw,85NhIBTeIcWn#4MP])<UFbw>Su;c53G,1B;o68'9,'hR,Ao}c;WRDLdI,Tfot6RDjJ=,g6C]st};BAqo,%R'PVz&35dKi,$&(H}a}4'jVxpR,(otdPnFol+@m+,$2zFZT>l6bfN')},.H7iPK'urWgX8L,$/P/jlx8CRbU6c3E,1$zQ0h[7?hL]_W1,|g`xt70(yfM}P[7d,20|@sC8(Bs|zC%dZ,k|HlS'JOm7=k'6(^c,1kFXtp^v+stBnOV+j,Z*Cn1fL@UChr6]~'%',0C^ugS@)L>[B;L'CRK,K?g(`CjKS.&tGbET#x6,.Em>%cW<vb)nfW<~VC{,?QFL?T$2Kc{JufC6~{e9,*?+s#Jqeh~GP*6uwTTPo,6c><B7Xl]VW9zp|&_@3ha,(Hns))4R3<e%Kq0'k8sk`,0Ll`g1]kFS9&*w>)r$%R3c,&pQ[$:LnJs0vf%r#8>n%63,*7]iDnSHhu%Zt2Ni+HFs$F8,%]k[T@PdPLvPqLE/CMj{Jlb,'KO@'PVfeao:#x$k?sAE=p2p,$gwG>ElP&4Z(0Zoln0_D7c^N,%aEL*u@o]1+]4'VVrU*dNZ5tr,$/hP4G@F$V8(6cjCDD.kOrk:T,$X+*ySRaQiVP}+TD0W3'2q/JJ*,d]7s=C}.a4g`s[clv]fyA{@v+,w:|9._Ts^gc:t3&ovcvOuXYU2r,KKk_fEY>4`<(y`ZPux`(L%b2[<,SFX`1mSa~z)AT5:vv<Lptq}7lJE,</=(BS8P<7:~Azh={v5{|LCf>%Q,?+?hL{VeVszS*Yz%k7U'^%k{f[2~,2_XJekASj<Ui7yV3gm*7NkK8Cr|u,3PSbp#~'9Kg%g'p$l204SLHpx2(8k,*x1d(?m4~f.]viFb[O:4E}rfe$fOm,*zUqNVMNXCBF)J(pf/hE'Kij8v$KR%,'T;SU;wHOa~pP[]EQoH:e(sf'Q3Hkx,'A)'[sp:NcqW(We{/G0BXRwGQ{GdcaD,%VSh5IOhPc(cu6]l_eAGMUHjH?(g'p#,%APLy6Q]}VZ=$1JVWMv/&y3ye`LH_Sd7,$Jr|S'NG{Q}pKr|[4+=S&m`C*k=5Kic~,$:+(#}tn1:b<v+b#M+ir/x>/Zet;8_mJ.,l$oE_7.RU3lLj:j?guP*fgNI>N:nO&^#,`>;wFF(7I3;P`d_A?Q}$uQFk76l<#L$co,KA@sWIf>z>Lg]4tg0LjM)|$|x$=[H5~<c,Cb~*U/~a&l97ZXA(8W31|R0fp1]<4q2=8s,9oi'}HwHd{iO?TXy1fyjhCrHZ|)OiPD:;A,5+:2g5BNpvqWa<8b9]:><H{]^=./mpYKeHd,0<uOKN8_eixZX?qx{z/n/rx6PovN4n?cHQ`,1B;o68'9,'hR,FaL}5N`BQBk,U5${LVF&rK,$aMhUb&(#p26B,'we<*i09Nhoo,']*J'8;zp3@bFp,;VH<[58QQLtxx,/4&*G*)0sTb|jN$,n0_Wyp}Y`Z@D>2,8Hn8VV^:$B|0M`Q_,%(l<8WnZ7{Be8%dl,FO2Ye`5oQf'87hRO|,'QdXKn(u_12smQFS&,ZSf4qZXVC5g3>Bm3*0,+h~b8hmeE+Pz7Lx1.h,vZQJCq(hAy`'4jcbxT[,4Tjs*quKD58:HyK[es>,$?WZBTx__[}2T6K_Mk=jd,>afz]|h=|TA#$^tK)G2<,$l'.o.?Rr+Mw?M?zH9ou=~,L~yMH&2C;NF8P*{]=N$R&,%FDL1~q+E@|=/|=GF2rIQjs,aAX.wxE{d+bO?vZM>452nx,&(OL?QDW`@f}8~T)|u|.M&t2,zF:/e8{LXX4.|m$1;w{s2'p,&q(M2~b69}da3K`P9G*MQ<>HB,$?c(Q[?xi>:_<9=hm4}Bc|#.1,'eJ7)ljsu@$w.54g&jS$)cpLcc,$fV_g27xG]uxaJm+~DlMad8QE/,(`VOfi<1Ro|^ioO_k<3'T6V}_gB,%9)zR.*&/7P2pih0a]^ct9MT&%N,)a9<:tNp&Pr2U_U50dZjx3Kq3r+:,%m1mFA8Em.(X/j4[jz[w)C_Ju@Dg,*e~)tOK=0]DyMV%PKax(4aha?y)Uc,&LIQm>qiCzI_B1ui~d@ygFuLX+Bvq,+m=<Fue2P(;k?&7H(jMWA}M94fqSq^,'2;V6S8?VrwA<p([pCV%=){%WzmH_[,.uMl_W9.87U6j2wgBpm7'KwzA|C;DhK,'vpSl>l]bv&M~nP145}feGuQ(;yUo3N,/|{KFZuEdSQs7H0I&_<9[ZIqcNVmuZm$,(e4o5^EM*K}XS{*%Rn2l6okb$o*nOPYX,1&?wb2k[LYaVqVEY*8^kTS+0K?EugU<3e,)U;Qhr6(}?+o7*A^(wK}m(~m@Dd3Iyt}_,2(7%UN5M&Qj5e0Z&UDUvY5BmVc.h)&a5Q1,*H(2)}Ms]Vv1$Cc2^WUAX'p_8)pN>Yo1*?,3%_A4]D+rWGfM?bIO$SN|w_8k]6u}s<+U'l,+;eGFUf5]yQHy(LrTtjPv_M{AZ[FnCa2Zz6,3yzK[j?{vFJMu&i:b.jwA0}hnIF:Xo(.nikJ,./R$9N?frIAFDyCF#_Fe1~Altq{i7af3{K7.,4lpzLlWWG/y.(|/UKDxP>dSImXv/q*oS?w_k|,.|yYdq;bHwFCvvl1ateXs{iQ5GnXE[SJpWz'a,5YRZHXj8Ob]ds[Y2s3MqO:.QC)q&SIhpZLaQDC,/oq7{r@t}Pk<9hj+=DiGfz9Pa^b4e6kc&.='lz,6B`z8$_WK6VvWr22kGw45S.pw}JL=G@(Ws9'(9m,0bOejY9ZOG+g`PgKHS5%:$Bp4#h>d2jDt5iFN:?"
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 65000
-- Candidate literals only. The changed values still require recurrence certificates.
def fullEarlyLiteral (k i : ℕ) : ℕ × ℕ :=
  if k < 3 ∧ i < 28 then fullEarlyTab.getD (k * 28 + i) (0, 0) else (0, 0)
def fullEarlyPrice (m : Bool) : Rates := fun k i =>
  let x := fullEarlyLiteral k.val i.val
  Load.unitCap k * (dyad (if m then x.1 else x.2) / (Event.width k:ℚ)^(i.val+1))

theorem fullEarlyMean : tableCost (fullEarlyPrice true) ≤ tableCost (literalPrice true) := by
  decide +kernel

theorem fullEarlyUpper : tableCost (fullEarlyPrice false) ≤ 1143258794/10^11 := by
  decide +kernel
theorem fullEarlyRoom :
    (151/138 : ℚ) * (tableCost (fullEarlyPrice false)*10^6 + 1 + 2/10^10)
    + 2510 + 3089 + 1136 + 86 + 101 + 99998/10^10 + 296733492/10^5 ≤ 22400 := by
  decide +kernel
end
end Short2755.Primary.RootGame.Alias29.Reentry
