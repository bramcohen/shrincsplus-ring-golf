import Mathlib.Tactic.Eval
import HeavyFinalEval2752

/-!
# Exact weights and cutoffs for all 51 `(k, n)` pairs (`n ∈ 29..45`) of `Heavy.finalDate`
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.RouteDigits.Eval
open LargePort

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

private def d89 (s : String) : ℕ :=
  s.foldl (fun a c => let v := c.toNat; a * 89 + (if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38)) 0
private def decL (s : String) : List ℕ := (s.splitOn ",").map d89
private def wDens : List ℕ := eval% decL "$or=kUExuUctvR^{{RvR4rrrnS)9s,&`eVW*grl+Gjn%=xx%n$Dfff^&1Ng,`VJw#GpmZR;EzIOvhQz:d^^])W:Qc,$A.qo#kb[7$Qgun{nQ#uPI==:20P#F,%^8d_$WE8I&#Ol^x]~$k|nUUO?;|#h,(<LI>&0fKn)#{Y=r;}&Wz^+*zYRy$P,/StnW)<Ls]1$x4VeR{*1v<54v5%s%|,:'j^01Suh:=&qD/K%w3>mSEDmE(g(y"
private def wNums : List ℕ := eval% decL "1x&#=>Jv}c.L6SJZE)vL6UBtTbnQ/Uh+IFmHgJNOPwCr_O'UIr,x_)R4vDkJkhlEVwpgO&/PwJ$$&[xlBA=hg;1NomN3l;k7oFi%,%~x;X&BKRNClzU>eC4*R2oECNT)a52${PK4Dmhdi8o]IE4BH^,%2T}R=7d4uL8L;<(EX1H*Vf+v>KnH4K`WyHGyS9kyi>~qxRjP_,%fH'9~<(60)#FpE.JM>3TJ+$<%n@`:toQ+m7.K7E(t#XkrlP:[,HT6TqqG4ozXYn9'TJuwkj1T|KPXZuK'+.N=sP{eI+=OFl2cJv,$GPIm*&yW|5RIK^]G_1tRQmPq65IaZg_Go{CNZ{Oo~VsMS(MD2,|#?r_/VhYy;f{2z'9y_G1Gk3]CeGh]4[gK[({h~B+SM<y(a{^,1fwyRGm7|G/VJq0]TXPW|g/HB=vlpG=d6OGt?wb}l26uDg7`d,8>(<QOZ?YiRHJOIF0qF{RiX}2*]Z]kQo>F6r)gm3?lyi@K~RX,3kNz@US5UCzyL#O:l}PScQeiKTorw1.(a5='eL}2||zocRu?C,%7Zg:TrAHa#*8H7/@9QC4~++@.j.9qO/1tXTbh'H(v3;[LGr@,0b@t~hT8s)|fB1Bi<ju'.wP{m1~xv(^B}9Sci>P=g$'rJ4.vf,.qva5.L)>#W3#M5a^Puqp.ah[s:`tyHf/$KPT+/BiCd_0%{0E,$PB{Qsl8<nbR?4gS}x1BygV&t%J)OQ#YrJ6HZg8c8xa@h9Shd,K5BUSw$Gpl9&witI^Eo5rP$}5aHg}brXmd*%4QSN)1'_|lq|,&5bZ>/k{F=9)D7ikDCOJY#4C2_QS&0~paOkc3JKnPOSBmUn#=,*RkL|PpL?{rP>rMLe(Oyx=eD;cW7?:zhK0G&QQU`:a@bi1r,}88WGR[3/}RBMk_)$U7HJikm9JJCkn$IJf0ObB0<2__;KTEy,01kx36x[/U$Xp%wF5oM3Kn^O*~i.V3@Qo/e}tP4+g*>@L`gH,2er~#3Loy]oizm'mCbrDjypNoRvT#=}toC7;g%6wAqBinE.|,&%Bhv$8fYz]G;@.?eherC6b%Evg8/8Z*dZ/>)o4r*k~&Q;'4,)n&T_nWq6X;~s>87H2LgWSZ^?%NDxRDq@>4'jg2=&d5dkrNr,T*9.BcZS.&|8V]C`VwY^pU&f;^0yZPdQ_|efG1%(MLxS83+,75S?iKznle:@esQ:NfIW]~~P&&$+;qIb7sCD1xkZ3q[km#9,++^O|PZ0&jS@LqTUvKF]Zjd7b%a3'*L*M9`SVXk4`z7w;nMT,^T3)1yNNT|y<A*18Y*J}ZmMlQZ58T3$T)F_/oEwdPgyZ2<f,K<&vuX~KUuM=Z>yR<?[c5HvYnK:%rm(kHleYB7g:qx/E3P1,%CY:vg?d)O(N84&J=j9.w07v0Q~+xR*x~uKD5uNV#DxB9xA;,5SN|0CX*sS(EQOi(8^SR^k*%qqGVjueUjKcS<;F}*IpZsbw,L7xNu&*Tl_{f^{'l@jV.H`z08e($qP.CP?&X9(KI7YtyoU5,`o]X2Mc{85;DPx^tdyaecLdG:s_>$iv_RZ1VpXO6om4Tkrl,'diV}Z']o}lF7UE{4o'L6.t>j:/|m[[NR&YaJJ]43^Sty#8,'uyN1%$Ni<yN915*RgL=fN.|.[Rlae6LyGOs=MA$m%sm;t?,54b$Y4;R]Y>Uj~I2D9ht8#KNFBG]^/>^.H~Q_[YcYa6vez[,$@=:PB=o*qEr$^O2/r>ykY1C`glQB`Evy$($@3lZ^~crnx(,2>(5*=PZ#H.o3.QJrwH9aWtWa<cY6ScU+i4C>Y;]1E3iW*,$R=9HZ*<O3TY$=uLf5(p)R{g?ukk30Yvcw9FvD.[]Hd&Np,4hZ_qCp11c~&Kuv6sIsUhAy9Vc'`Abpk$g$;Y/6l11w=BP,>=|mVNx/vwxiU_H5Mwt4T6;yi.vr?r)uuXSnCWtc]dn(*m,WWy3C_43ds7V.S%`vE`X:LUU]B/&XKM3qeq`W*6QgGRiz5,5`URt]~TATiH*5O^bL*KAVAp<blw;k$AF#ZX?8_l@sfSe0,%yLM?JcRWA6;H)fnFyrCc%@`a4Vg4~L}/QX<|rUxoMgO9o,1y@'g{cV#^Z2N~S~wWT3FD^]*_7.ARL+ZLSjvXv9jxi7{H,'?x3|:T0=3m0n:<`ma<PxlVJ;c9;O=5;HfNy%AFs<~+ti^,%aRLS$hi&bb<1p`y5(j{[X${j*K%^Db]H{lui.b.pRx;]q,)NZarDvH4#S0t6Sq3Xn;*3n64K}d7=6v(y'4}BT9_]+Yr9,$*`KVt7aBnO0^Qpac*[}LBEv3K/5LIwW`91sySyGZ#*_T/,Yh4$]0st32?(Y%j9/ckSf@QSQ&L&O4^J_bGV4YSXixmc},$XcQRmr;u?Tke~[oUAuB9pVB6QR(:Ib.@pE3y`l1Rh}1)S,<r2Rq.7eoD|KDmm*vx[SotmoCMr]&oUm'603oY#DA?B3}"
private def wDidx : List ℕ := [7,2,2,6,5,7,7,5,7,6,4,6,7,5,7,4,5,1,7,2,7,4,3,4,2,5,6,5,5,6,7,5,6,6,5,6,3,0,5,6,4,7,5,4,7,7,5,7,7,5,7]

def finalCut (u : Fin 17) (k : Fin 3) : ℕ :=
  match u.val with
  | 0 => match k.val with | 0 => 110 | 1 => 109 | _ => 114
  | 1 => match k.val with | 0 => 112 | 1 => 111 | _ => 116
  | 2 => match k.val with | 0 => 114 | 1 => 112 | _ => 117
  | 3 => match k.val with | 0 => 115 | 1 => 114 | _ => 119
  | 4 => match k.val with | 0 => 117 | 1 => 115 | _ => 120
  | 5 => match k.val with | 0 => 119 | 1 => 117 | _ => 122
  | 6 => match k.val with | 0 => 121 | 1 => 119 | _ => 123
  | 7 => match k.val with | 0 => 123 | 1 => 120 | _ => 125
  | 8 => match k.val with | 0 => 124 | 1 => 122 | _ => 127
  | 9 => match k.val with | 0 => 126 | 1 => 124 | _ => 129
  | 10 => match k.val with | 0 => 128 | 1 => 126 | _ => 130
  | 11 => match k.val with | 0 => 130 | 1 => 128 | _ => 132
  | 12 => match k.val with | 0 => 132 | 1 => 129 | _ => 134
  | 13 => match k.val with | 0 => 134 | 1 => 131 | _ => 136
  | 14 => match k.val with | 0 => 137 | 1 => 133 | _ => 138
  | 15 => match k.val with | 0 => 139 | 1 => 135 | _ => 140
  | _ => match k.val with | 0 => 141 | 1 => 137 | _ => 142

def finalWQ (u : Fin 17) (k : Fin 3) : ℚ :=
  let idx := u.val * 3 + k.val
  (wNums.getD idx 0 : ℚ) / (wDens.getD (wDidx.getD idx 0) 1 : ℚ)

theorem finalWQ_eq : ∀ u : Fin 17, ∀ k : Fin 3, W k (u.val + 29) = finalWQ u k := by
  decide +kernel

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.RouteDigits.Eval
