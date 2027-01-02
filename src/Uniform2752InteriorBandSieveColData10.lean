import Uniform2752InteriorBandSieveColCodec

/-! Key and weight trees of column chunks [(7, 4), (7, 5), (7, 6), (7, 7), (7, 8), (7, 9)], with their key lengths and weights checked. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveColData.Codec
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def ch7c4 : Chunk := eval% mkChunk 7 103621547038787371099 1822408945065017999577 "s#e9`b0*b.CbEqiaS8BS5{arfar(b5@ao^b.}bGUbF3icS9'S7%as*arIb4{at|b24bG5bIEidRy%S(sS6Fa9vaR/aUDaV,am4b/Eb,^bE0ieR}>S4ua?za]la^Tao=b0HbH;bGzigRz+S6aa95aT;aS8amQb1.bJhbH`s,f#)9WdT^?oj*9WacZ8q^>Nj+9XLg^<}j,91GdUh4WaLW`LZ8:^<Kj.9^X:^A:j/9ZE4Z8P^<cj09^VN^>'j191LbUq)UtFWw6ZC}^Nxj29^Wu^?.j39Wc.Z96^@Zj49XML^=Bj59UqJZI6^YPj69We:^@4j79Wtu^Q:j89Xe6_s]j9Q1K|UhTUrZWvPZ?e^EAmUUhuZDy^V>mWWi2^G>mXX`X_h{mZW`]^=cm[WcNZ96^@{m]XMm^=Bm^1GdUh4Wa+W`+Z8:^<*m_^X:^?.m`ZE4Z8P^<cma^W4^>'mc^WT^A:mdWb'Z8q^>omeXM+^<}mgWdu^?os)f$)9WdT^?Nj*92#,VBsXS{[1H_@{j+9WbH[,J_HFj,91*;1}5TzDV@qV=eXQ8[+3_Cuj.9]4g[8+_Euj/91|;X{ZXR4[*e_CLj09],][0<_ETj1919/225U/eUN'VvuY<w[al_tTj29],}[2'_E4j392&?VD_XZ#[7m_BFj49Wco[,k_Hgj592@vU0)YPe]H._t+j69VE#[7F_Imj79Vj}]/2`).j89WtT^Puj9Q16=2(`TzeU)PVjmXek[B7_J_mU2;7T{)Xz>]+%_Y0mWVO@[a<_}_mXWiR^NHmZV>:[)y_H%m[2$3VA+XWs[4:_@:m]Wd4[.0_I+m^1*;1}UTzDV@PV>)XQy[*M_D{m_]4g[1c_Eum`1|;X}%XQN[+J_@Zma].B[/w_Eumc]+6[4T_D.md2#,VC8XSZ[0c_B%meWbi[,)_HFmgVE#[7%_ILs&f%*92#,Y..XT@[1'_@{j+9ZF:Z9w^Aaj,90mf1ZI2%5T62Tn%TlaVAaXUU[2{j.92#,Y..X^w"

theorem ok7c4 : ChunkW gL ch7c4 :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def ch7c5 : Chunk := eval% mkChunk 7 1822408945065017999577 2464514147944589557865 "s&f%.9[1'_A@j/91XIVW0VH@XP.[&q_<&j092#,Y'JX_<[/]_Aaj190{z1d`2<zTFRUH#UGeVmBY$r]*+j292#,X|@Z9V[/<_GDj391[[Ts:VI%X^][%J_<hj492'$Ud<X[)[8s_?4j591i(TR:Vw4YX:]/}_iOj692'ETsZX]P[98_F_j792@UU+sYH4]Fc_~'j89Up#ZH0^Xkj9Q0rC1aM2(GT6RT8'T{{VikXg|[AumU1cfT6sVVuX|0[?a_YUmW2;xT|PX|k],+_Z6mXUiZZE_^W#mZ2#MTm6XOB[.V_;]m[1ZvTn]VAwXUm[$e_>Sm]2$3Uc6XWR[5@_>.m^0mE1X~2$/T5mTmaTl@VH)XOr[/'m_2$3Y='X^6[6g_G#m`1Y/Vj<VB]XVR['6_<Gma2$3Y<BXXX[6F_Aamc2$3Y;]XW2[3T_Gemd1[;ToBVF4X[q[%)_=,me2&`UcwXZD[8R_>omg2'ETs{X]0[9X_F>s$f&,90mf1ZI2%5T62Tn%TlaVAaXUU[2{j/91+b1~|Tv+Ts#V@6XLZ[%p_DZj091H(Ug.UemWf0Z7u^;fj19#0m0Qd0{M1>ISLZSo0Sp<TF%UGMW1ej291+b1|pTv+UeLV?PXO+[(b_Boj390nK1Z(2$pT9eTp2Tq_VD2XU5[2Zj491,&1}5U$HVENVEuXPR[(A_Boj590tO1d?2<YT:JU2aU2FVmcY%7]*Lj691,h1~;TrTUf2VG@XSD[)h_C4j7918(20IU$iUMBVn#XvP[b1_tuj891LAUi{Ut%WvqZ@)^Ebj9Q#/g0pW0r714,T5+T7cTuVT7LT{dVO}mU0px1]52)MT5LT:4TuwVkVXv5[@NmW1412)f"

theorem ok7c5 : ChunkW gL ch7c5 :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def ch7c6 : Chunk := eval% mkChunk 7 2464514147944589557865 3091487361630013227099 "s$f&9WT|0U0TVZRXa2[@*_YymX1JvUi:Ur{Wv0Z:g^B/mZ1+A1|/TlqTqyV?0XYi[#d_;Dm[1*|1Wx1{1Tn<TpsV?qVDRXNK['_m]1HI1|/UbqUdgWekXY'[$(_:_m^#.a0m$0n?1*xT4gT9NTk{TowTqGV>wm_2%92$GY*]X]q[5aXYH[5(_;#m`1ZU1X=1{rViwVB<XV2VGeXNl[#Fma2%Y1{IY;}XX8[6%XZo[+t_=qmc2%z1~[Y;<XVm[34X[T[)&_C4md1,G1Yd2$pTn}TpRVFZVCmXTp[4%me1Hj1}5UcVUe+WfPXPs['|_Bomg1.,1}vTr4TtJVF{XR_[)G_Bos#f'1A1c$TELVqPY+2[M4_]hmEZw:mMZw:mQ1WCV<oV=>XL6Zuc_(vmUZw:m^Zw:j5AVyVZv__.kmQW.wZyP_)Rj7AY[<_+8mQYZw_*sj8AZImmQZImj9Q#%00AC0A70E7S<#S<JS<.S=zSH>mU#']0AC0Nf0^GS<#S<JSGPSg/TH{mW#*.0CO0]90zOSHmSFgSbmTJdUD_mX#+u0Fb0e(1$SSNqSNVSz}TX7UywmZ#*.0CO0`K0yISI2SEaSo{TI~UEem[#']0E[0M?0^&SJ8SIySK'Sa*TH:m]#*.0GG0^`0yISOVSPBSnTTGQUEDm^#$k0AC0D(0DQS<#S<JSHVSF/SE+m_#*.0c(0a10z/SiLTOyS{cTKIUFkm`#&w0N10QW0_nSGgSfaSKHSn9TN>ma#)H0_10b70{vSg@TI4SaFTMvUE#mc#*.0]E0`l0yjS}DTJ:S{BTK(UFJmd#']0E;0Lz0^&S;uSG%SIXSJcS`fTHZme#*.0G&0^`0yIS>%SO6SO}SnuTGrUEDmg#*.0DU0`*0yIS;uSF@SE@SoZTI^UF)j:AY[<_+XmQYZw_1Vj;AVz<Zzw_6ZmQY`4Z}H_)sj<AY^'_2}mQZK8_7:j=AW,PZxk_/0mEZw{mMZwZmQ1iIW+)Vx{YY@Z{g_0?mUZw{m^Zx@j>AY]B_0qmQ_*H_8@j?AY^i_16mQZzLZ~N_7aj@AZJ2mQ_2R_3cjAMW5aZv>_.)mOY_N_.DmPZJRmQ#/%0nl0oE1.jTF2T4PTu6T4:"

theorem ok7c6 : ChunkW gL ch7c6 :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def ch7c7 : Chunk := eval% mkChunk 7 3091487361630013227099 5364183807217251909723 "s#f'AQTtzVIymRY[]_+ymSY`uZ|c_0VmTZKy_6umU1iIVwJVx:YX{Z}2_*AmV_/a_7{mWZz+Z~._7amX_22_3BmZ_8w_9Fm[_4>_5Nm^1iIVwkVy@YYaZ|+_0?m__6)_5om`Z~eZ~N_7ama_3y_3cmc_,T_8@mdY_oZ}H_)smeZJs_7:mgYZV_1VjBQ_5#_5ojCQ_4__5NjEMZwZmQ1iIW*eVxZYXZZ}2_*AmU[9im^Zw{jFQ_8V_9FjGQZygZ}i_7ajHQ_1m_3BjJQ_/@_7{jKQY`TZ|B_0VjLQZKX_6ujMQW5@Zv>_.)mUZwZm^ZwZjNQYZ6_+yjOQY_._.DjPQZJRjQ^W,0Zxk_/0m`Y^H_16maZJ2mcY[}_0qmdVywZ{<_6ZmeY]c_2}mgYYq_+XjU^Zw{f)*9X(uZQ%^c%j+9X):]]a`LZj,91@z2EhUODW<uW:oYeF]XW`FBj.9^(@]k4`G}j/92DMYzqYns]Wi`>Jj09^&u]ku`G}j191Dr2KlUVNV'@WSDZ':]o;`]%j29]|0^`.`Eqj392HEWCuYo8]j4`<_j49X+%]d)`Ngj592RAUVoZ,.^/T``qj69WD:]g}`QXj79WNV^%y`fqj89X1e^h_j9Q1C*2M7UOeUTLWLZZ%.]rM`RJmU2OpUP)Yyu]z4`S'mWWFg]vV`demXX2k^h_mZW;e]V]`K4m[2G`W=qYgi]^m`;ym]X'.]aX`Mam^1@z2FnUODW<TW:NYn]]WQ`E]m_^(@]eq`G]m`2DMY}cYe}]Xo`>kma^&u]`R`G]mc]}w]_+`Fwmd2H$WBoYj{]dq`<>meX)Z]]@`KumgWD:]hB`Q8f*,91?t2EGUQPW8]W?LYcZ]SY`Hoj.9ZV:ZR+^_Nj/91ijWHRWARYec]MP`3,j092CGZ#.Ym+]QD`6Zj190}f1n|2PQTS@US%UT2WKXYx=]|+j292CGY|<ZMo]Q#`=#j391kUW@BWBXYlL]O<`7fj492G`X(4Yj:]`y`8gj591onUUHWPmZ)c]sN`Snj692H$WC4Yl%]e6`A]j792MCWJ>YwH]xH`XFj89X.RZTX^g>j9Q1Bf1lO2I&UQqUSFWMaWK8Ytf]n8mU1oMUR6WIcY{F]p]`ZWmW2MCWJ_Yw']xi`XFmXX.sZTX^g>mZ2G`W?]Yh.]_R`?Pm[2DnW9XYb)]R)]Lk`2&m]X$]ZM.^^'`2Bm^1?S1jd2DIUQ0W8<W?+WA<Ydf]PJm_^*L]eP`Ii`=em`2DMZ%ZYcq]TV]Mq`5Yma^*+][Z`Ii`:smc^(a]Yo`IH`>)md2H$W?}YjZ]dP]Nw`8KmeX&'ZPa^ba`9+mg2H$WBoYj{]dq`<>f+,91MhU~yX%LX(#ZN_^]*j.9^'{]ay"

theorem ok7c7 : ChunkW gL ch7c7 :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def ch7c8 : Chunk := eval% mkChunk 7 5364183807217251909723 6558610485989945376859 "s#f+.9`;4j/92A[Y~'Yho]Tw`:2j09^$H]b_`;4j191Cl2KKUY@WOFWOmYxy]nv`]%j29^'{^ZP`;4j392G`X(TYiu]`8`9Lj49Yc%]V<`J.j592Q;V$DZ(6^+B`_kj69X){]^F`L:j79X/8]uP`c>j89Yra^emj9Q1Ot2M7V#>V%TX3aZ$i]rn`RJmU2OpV#_Z#X^#s`V:mWX/X]uP`c>mXYs%^emmZX*@]^%`LZm[X%cZO:^a:`7@m]Ya:^Zqm^1N,2BUU~XX%+X'_YhX]T?`;am_^ja^c@m`ZVZZNu^]B`:Rma^j@^`omc^ja^b:mdX&'ZPa^ba`9+meYaZ^_'mgX)Z]]@`Kuf,190}$1mv2OKTTFUPuUO4WILYyC]{%j391A?2FnUV.W9BW=aYbT]RS`HNj491NMV$eX$FX&yZLR^[Ej590}$1mv2OKTTFUPuUO4WILYyC]{%j691A?2F,UV.W>aW;4Yfm]W1`E]j791A`2JEUTcWGwWF6Yv+]t9`Xoj891O3V$#X.<X0NZS}^e;j9Q#1R0|`0}Y1BbTTFTS)UNNURkUSvWLFmU0}$1n;2O*TTFUPuUO4WP6Y};]}2mW1A`2JEUTcWGVWFVYv+]tz`Y4mX1O3V$#X,wX0oZS}^e;mZ1A?2FMUV.W>@W;TYkJ]Y=`Fcm[1@Y1kI2G[UW4W8}W=@WA}YfQ]ZFm]1Nn2C;V%)X$%X&XYi>]UE`A#m^#120|?1?G1@UTTFUPTUNoW8%W<CW::m_2Op2C[Z0VY|%]zTZMX]Ph`4Vm`1mA1jC2B=WT:WH<YyZW@wYe*]S<ma2NI2C|Z/qY~s^$yYlq]P&`5<mc2Op2G3Z0VZ.u]}FZOe]Zd`4wmd1?S1jd2DIUQ0W8<W?+WA<Ydf]PJme1N,2BUU~XX%+X'_YhX]T?`;amg1@z2FnUODW<TW:NYn]]WQ`E]f./9ZUTZP@^Z6j09]~}][{`4)j191CK2K*UZ%V&Z"

theorem ok7c8 : ChunkW gL ch7c8 :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def ch7c9 : Chunk := eval% mkChunk 7 6558610485989945376859 8367904614688277921883 "s#f.19WL{YuF]o|`]gj29^':^^c`4)j392FzZ/PZO{]Z{`>)j49^,8^]]`@Rj592OpZ0VZV#]}g`d'j69^0)^`N`G<j79^._^*w`YHj89^kg^iej9Q2Md2P(Z0VZ+H]wcZ%N^'t`RkmU2OpZ0VZ/:^$8`b}mW^._^*w`YimX^kg^iemZ^0)]jo`G}m[^0)]kT`Ii`BBm]^lL^dFm^2Op2G3Z0VZ.u]}FZOe]Zd`4wm``gF`d>`?0md^(a]Yo`IH`>)me^ja^b:mg]}w]_+`Fwf/191B$2JfUYaUU2WM@YsZ]mO`Z:j29ZUTZN4^Z6j391jpWRoWB8Yg.]N6`3Mj492BbZ(mYiT]U]`5uj591mAWT:WPLY}R]qB`T3j692DMZ+_Yka]YT`?qj792IlZ)sYvc]u6`X%j89ZW@ZT8^eRj9Q1nG1lp2LzWT:WH}Yz@WQ}Yu*]r0mU1mAWT:WJ'Yza]p}`TtmW2IlZ)sYvB]tP`X%mXZW@ZT8^eRmZ2DMZ+_YgH]X.`@6m[2DMZ,eYbk]Sq]NV`9rm]ZX%ZLi^[]`6:m^1mA1jC2B=WT:WH<YyZW@wYe*]S<m_`h+`bR`A<m`]~<]qX`TJ]M0`2hma`eZ`Zi`3imc`gF`d>`?0md2DMZ%ZYcq]TV]Mq`5YmeZVZZNu^]B`:Rmg2DMY}cYe}]Xo`>kf0191OSV'VV&:X3@ZS]^dvj29]~}]Q_`4)j392FzZ.JYmL][@`:sj49^+s]c#`@Rj592NIZ/qZ*c^%>``Pj69^/#]fV`G}j79^,y]y'`[Tj89^k%^gXj9Q2OO2I?Z/qY~R^%_Z)F]vE`U}mU2NIZ/qZ#y^&e`[8mW^,y]y'`[TmX^k%^gXmZ^/#]a8`G}m[^/#]Uw`Ii`6{m]^l+^_im^2NI2C|Z/qY~s^$yYlq]P&`5<m``eZ`Zi`3imd^*+][Z`Ii`:sme^j@^`omg^&u]`R`G]f19Q#1s0~K0~?1EtTTFTSkUXkTRoUX3WT6mU0~l1m52NETTFTT0UY0WQ<Yul]wNmW1D12I`UTcUXDWQXZ$H]v$`W'mX1P9V$#V&{X4%ZU'^fAmZ1E72L1UV.UW_WSeZ'Z]o[`]Fm[1DQ1oA2PQUW4UUsWR_WKyYwx]|mm]1PY2KKV%)V%uX4FYxX]nU`]%m^#1R0|`0}Y1BbTTFTS)UNNURkUSvWLFm_2PU2LQZ0VY{a]{:Z'{]pA`^+m`1nG1lp2LzWT:WH}Yz@WQ}Yu*]r0ma2OO2I?Z/qY~R^%_Z)F]vE`U}mc2Md2P(Z0VZ+H]wcZ%N^'t`Rkmd1Bf1lO2I&UQqUSF"

theorem ok7c9 : ChunkW gL ch7c9 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Uniform2752InteriorBandSieveColData
