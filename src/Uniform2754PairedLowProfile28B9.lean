import Uniform2754PairedLowProfile28B7
import ShrinkProfile2752
import Uniform2754PairedLowProfile17B9
namespace Alias29.PairLite.Tape.P1.Compact.Profile28B9
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 750000
def catHex (n a b : Nat) := (a <<< n) + b
open ShrinkProfile2752
def low : Table := fun k d i => (capital registered 16 9 k d false i, slab registered 16 9 k d false i)
def wide : Table := fun k d i => (capital registered 16 9 k d true i, slab registered 16 9 k d true i)
private def n0 (s : String) := b91Nat s 0
private def m (n : Nat) (i : Bool) (g w z : Nat) := restore (20*n+365) (3*n+3) g w (if i then (((1<<<(3*n))-1)/7)*4 else (1<<<(3*n+1))-1) z
private def g0 := eval% n0 "$B|P>QB(?;b}FSCK$Wm{&cO9::_$go{r26Qu7:nab{`I;vV]:Q"
private def g1 := eval% n0 "&o+r~FzQ*UF?H6bH}OERgQe}K>I%{,9(NH_T2ivV]:Q"
private def g2 := eval% n0 "{%7Pq9EjFq)qUaCh.pt4]Jh,o,;9S?is,2^&c8G2(]:Q"
private def g3 := eval% n0 "%ec?MVqm(E.GOh=a>wpp9>R6tykB,8V|u2(]:Q"
private def g4 := eval% n0 "(Et|4$B97'hxT,Gg)?9o2jwy~#X)|ArJ]o&Vr$<chq^`(]:Q"
private def g5 := eval% n0 ".sj7q;I69NMWy~0b5bEBz4'pUj/BHw;vV]:Q"
private def g6 := eval% n0 "3>GM|Um#B5S7Zof^xxP){%txh3_/oHy9t]Z0`(]:Q"
private def g7 := eval% n0 "9QUse(Byq7$e0IXy=6|>`,bj{%@?tAKeS>2;J(+l$HV]:Q"
private def g8 := eval% n0 "OQ)tG&_mztq?j{VekfOEke7D7)QC^`(]:Q"
private def g9 := eval% n0 "$y#?SV2[9nUG9,q:t0vxQ0qrJq>$HV]:Q"
private def g10 := eval% n0 "b3Wru76$Bk+sK@wWfd{?o/Ue}cXS?^g|TRHV]:Q"
private def g11 := eval% n0 "4/`vT'#d^2;kZ@566vfNPAio|$g8v~X=uN.cW&o+;Uw|4shQ"
private def g12 := eval% n0 "eR`]04%oT^(0I:imp]vt|A(As)yx^}A1WsNk<3>E'7bshQ"
private def g13 := eval% n0 "$*sw}]Beo1:25Pw<.j0B+RZOU|w0&c8G2(]:Q"
private def g14 := eval% n0 "%&RfYa^Z'%B>[?{hf5/sxNF`2{*hWwx8w[U7bshQ"
private def g15 := eval% n0 "%s)_PTe/@2T8U`$(9DS^Ut>9AN?jeWx>Z?Ov/)b3N4shQ"
private def g16 := eval% n0 "'%wNtR#3vl(z1X'?'fJs/*Kdghy(8PuWN[Sa^iM%(t}9lebshQ"
private def g17 := eval% n0 "'CQbyQDt>X}]j~`)O)UBF)Iy7v_T2ivV]:Q"
private def g18 := eval% n0 "(m#wXaOpfL_3dATi^JfkQJVX>Ts'7bshQ"
private def g19 := eval% n0 ").V4l$wm0*#tpxu;3WG]kI1|Ps;:fijchq^`(]:Q"
private def g20 := eval% n0 "/N>Y}2qQ:_0w6]'8zL.V7S2z?t9+s?d4I7zZP>ebshQ"
private def g21 := eval% n0 "5H%hi$MS4CyS,}]=w>5CR=bgt]Z0`(]:Q"
private def g22 := eval% n0 "<N8h2*b6T@&UEfW%c=XS/_[t~O&#x(+l$HV]:Q"
private def g23 := eval% n0 "Qt4Gw`H$#XW_oP4xlkN8s+`l9RyGO8mf_tmI|4shQ"
open Profile28B7.Z
def high : Table := fun k d i =>
  let f := m (k+d) i
  match k,d,i with
  | 0,18,false => f (g9<<<25) 117 p0
  | 0,18,true => f (g21<<<45) 98 p1
  | 0,19,false => f (g8<<<26) 124 p2
  | 0,19,true => f (g8<<<46) 107 p3
  | 0,20,false => f (g5<<<27) 130 p4
  | 0,20,true => f (g5<<<48) 113 p5
  | 0,21,false => f (g3<<<28) 137 p6
  | 0,21,true => f (eval% b91Nat "+2)wFcVH4,C4M9r#uiSQdtT]`oC#?bcxaN4shQ" 51) 116 p7
  | 0,22,false => f (g10<<<29) 143 p8
  | 0,22,true => f (g14<<<52) 123 p9
  | 0,23,false => f (g6<<<30) 149 p10
  | 0,23,true => f (g6<<<52) 132 p11
  | 0,24,false => f (g1<<<31) 156 p12
  | 0,24,true => f (g1<<<55) 136 p13
  | 0,25,false => f (g2<<<32) 162 p14
  | 0,25,true => f (g2<<<56) 143 p15
  | 0,26,false => f (g7<<<33) 169 p16
  | 0,26,true => f (g12<<<59) 146 (eval% b91Nat "<Ci5Mfw9$gy>]>G`sk4P+WvKCX'w)46AO22&2DR}mq*$0hw*{^6Pwdz$<>}eZGk|Obv1P:?~MP`p;HTb/Ml=Lje5Z57{ZW6=HYb#6Y<|Tizi4O7';&fbe|C>&@6]'Fq;{wc~flVuN<K)7m1&ewUk|U(0Z@p'K[RZV^kb*gfSenPR6`T;qkcdW3Ua>#QKJK<n]DVrK?@WSy_rwVe}c*8c*SfPvQ;|[/Q1W=?7so+S%lt4IL.&=7>RpEZ09o^1y<?Gx/&use}?F,N_2j0^S^OW;lV3rqU~Iq`C{GRx>&|vCU`,*pAx5P?q`BayYF3RDy)ZT#km7IX&4AU,_6#~.y]f~zR`^/Q/'r@<#,])]HA`C9oqPoI*bsy0&4*'q'=G9<&B&rfu4HUO1<HWhh=NOCnrbopPk~}3M>Rp@C.Xw61N4OGlM('o`9kezgpT7DbPf|T8>G2n@Q^=x|Tm7*Ti2qmwc?t};%x):iKVAjoroKh8CgXClsGh'J9P$:V3r8|kt''=X:u&NxXY=wb#Mfh{>Ss=o96Ob:/3^NaS>H1f;S3a82moFKu$_9Qdi~y99PO1" 1)
  | 0,27,false => f (g4<<<34) 175 p17
  | 0,27,true => f (g11<<<63) 149 p18
  | 0,28,false => f (g0<<<35) 181 p19
  | 0,28,true => f (g0<<<64) 157 p20
  | 1,17,false => f (g9<<<24) 115 p21
  | 1,17,true => f (g21<<<42) 97 p22
  | 1,18,false => f (g8<<<25) 121 p23
  | 1,18,true => f (g17<<<45) 101 p24
  | 1,19,false => f (g5<<<26) 128 p25
  | 1,19,true => f (g5<<<46) 111 p26
  | 1,20,false => f (g3<<<27) 134 p27
  | 1,20,true => f (g3<<<48) 117 p28
  | 1,21,false => f (g10<<<28) 141 p29
  | 1,21,true => f (g14<<<51) 120 p30
  | 1,22,false => f (g6<<<29) 147 p31
  | 1,22,true => f (g23<<<52) 127 p32
  | 1,23,false => f (g1<<<30) 153 p33
  | 1,23,true => f (g1<<<52) 136 p34
  | 1,24,false => f (g2<<<31) 160 p35
  | 1,24,true => f (g2<<<55) 140 p36
  | 1,25,false => f (g7<<<32) 166 p37
  | 1,25,true => f (g7<<<56) 147 p38
  | 1,26,false => f (g4<<<33) 172 p39
  | 1,26,true => f (g11<<<59) 150 (eval% b91Nat "%bLngDO36YMYeC0R3[#67PqWbHK;~wP@>PX7n%<(~~65}Q78AGL[x,G=cRWiX)u>`QtpJ1^H_u]gR#RnJ+u;duh*Fy{>x[6iIxku7q|OJ7EM=5m+oZniY_?FnABO[=k(DLV;%<5>of~k68^/|tq:B5~8x8?Z(<Y&IH[&H3FMo}@>J'un2j[Gs?~{+Po@O].&i_gd3[oYL]U^7m{4~GrwMvKN`xEg?pcd/@REgeo_qA;/VrYf0([UNobJ'5/@[nQ*+(e8dcW=48CHWm[~E=cg+IoC]{dJqat+F$D1Ov]Y'<vB(TXN%NNg8jl$D30N>tgF[*8$|8n6U^82V#}qPCPBj$P|a>@J7#`?~ob3[4E2S`#ZdzN0U?LLz,k(<E|Hco_{%ZCuXogxau0t/B%,Evcg.QmF]Ho1vm>8oRxs@G*#@'3%t`tj}k,tARf/CqAHm$zF,m9)tyIXRhR{9%aSz)4u%C#5zJ_w7D3.[7~,$Qb)B2%7DL9@fU>_^|1dzKBX@%Ly;::8rgIIusgz[a4v^t5;gP4,%xp9&:G>qh@oKcp:NR/d|SY'm.2A9P;ICdtUPpbM$Zy='ha)Iew(6Ow05iT5pr~ou{F0?X|=:t*" 1)
  | 1,27,false => f (g0<<<34) 179 p40
  | 1,27,true => f (g16<<<63) 153 p41
  | 2,16,false => f (g9<<<23) 112 p42
  | 2,16,true => f (g9<<<43) 95 p43
  | 2,17,false => f (g8<<<24) 119 p44
  | 2,17,true => f (g17<<<42) 101 p45
  | 2,18,false => f (g5<<<25) 125 p46
  | 2,18,true => f (g13<<<45) 105 p47
  | 2,19,false => f (g3<<<26) 132 p48
  | 2,19,true => f (g3<<<46) 115 p49
  | 2,20,false => f (g10<<<27) 138 p50
  | 2,20,true => f (g10<<<48) 121 p51
  | 2,21,false => f (g6<<<28) 145 p52
  | 2,21,true => f (g23<<<51) 124 p53
  | 2,22,false => f (g1<<<29) 151 p54
  | 2,22,true => f (g20<<<52) 131 p55
  | 2,23,false => f (g2<<<30) 157 p56
  | 2,23,true => f (g2<<<52) 140 p57
  | 2,24,false => f (g7<<<31) 164 p58
  | 2,24,true => f (g7<<<55) 144 p59
  | 2,25,false => f (g4<<<32) 170 p60
  | 2,25,true => f (g4<<<56) 151 p61
  | 2,26,false => f (g0<<<33) 176 p62
  | 2,26,true => f (g16<<<59) 154 (eval% b91Nat "p`P/<5i7pe1}wmTBM=:Tizia&vk%ROm<ag$tTytrPJU2v3FG1m(H*sg8%5:HUOUT?[c<i{B$.z,/*StjrFCDvPVF0Lm{EDiS%$t*;tQKKD/o+qsJia@:Xp,oQhN*Wl[vWqwF00l,'3aiGh?B=F3+FA73PTwTo@3pp{t/<]Wi,7H)M(}.w$lKMRRube=;kMt{0$tt+}DeEU)Gk]O}7@2ne=YDWi,5<WwwTSTsCWBtST$WR{5%XO4_sQvj2o01~#MEg5il@oNc?_psaHt}b>dQZ+Z8M~J>zxdEWRWHvTvt5RYoAgH@`%|6bPRuZ7P0Fz@m~ZjIIq$oG}q`(%m/vAXfZXcqdvyltPhc,r2y8RXYBaZ~Liq59.[=?Ah+Km+7cJ5O@evDaZbH9nfO2G7OV`t,ct`eE6j29y>33st?tyradJCiX_9E(a_0z*E<k?;&yfmF*rdRJ^QQLkTukQf`?Dl;X`?$H#<8aPS:03rh9FtE^*[;u~B1oicceGFcWn(Wt>MSU_d=[bYGl`FsIePy,X9;2UcQ'F3c$y{jV~#8aqr1&ZtAYLA#eImE&r$6`R7C^c,IJls|t3pz[f3&`xDjet_TacehU69B2g6(<LdJ%>oOLfp^svTi<%n8NOx:n<$HkK(ZlSE+ESxY~1" 1)
  | 3,15,false => f (g9<<<22) 110 p63
  | 3,15,true => f (g18<<<40) 93 p64
  | 3,16,false => f (g8<<<23) 116 p65
  | 3,16,true => f (g8<<<43) 99 p66
  | 3,17,false => f (g5<<<24) 123 p67
  | 3,17,true => f (g13<<<42) 105 p68
  | 3,18,false => f (g3<<<25) 129 p69
  | 3,18,true => f (g22<<<45) 109 p70
  | 3,19,false => f (g10<<<26) 136 p71
  | 3,19,true => f (g10<<<46) 119 p72
  | 3,20,false => f (g6<<<27) 142 p73
  | 3,20,true => f (g6<<<48) 125 p74
  | 3,21,false => f (g1<<<28) 149 p75
  | 3,21,true => f (g20<<<51) 128 p76
  | 3,22,false => f (g2<<<29) 155 p77
  | 3,22,true => f (g15<<<52) 135 p78
  | 3,23,false => f (g7<<<30) 161 p79
  | 3,23,true => f (g7<<<52) 144 p80
  | 3,24,false => f (g4<<<31) 168 p81
  | 3,24,true => f (g4<<<55) 148 p82
  | 3,25,false => f (g0<<<32) 174 p83
  | 3,25,true => f (g0<<<56) 155 p84
  | 4,14,false => f (g9<<<21) 107 p85
  | 4,14,true => f (g9<<<39) 91 p86
  | 4,15,false => f (g8<<<22) 114 p87
  | 4,15,true => f (eval% b91Nat "$LQ8_3.{Jr`TxAtc2D4L/D0_)^7R'w|4shQ" 40) 97 p88
  | 4,16,false => f (g5<<<23) 120 p89
  | 4,16,true => f (g5<<<43) 103 p90
  | 4,17,false => f (g3<<<24) 127 p91
  | 4,17,true => f (g22<<<42) 109 p92
  | 4,18,false => f (g10<<<25) 133 p93
  | 4,18,true => f (g19<<<45) 113 p94
  | 4,19,false => f (g6<<<26) 140 p95
  | 4,19,true => f (g6<<<46) 123 p96
  | 4,20,false => f (g1<<<27) 146 p97
  | 4,20,true => f (g1<<<48) 129 p98
  | 4,21,false => f (g2<<<28) 153 p99
  | 4,21,true => f (g15<<<51) 132 p100
  | 4,22,false => f (g7<<<29) 159 p101
  | 4,22,true => f (g12<<<52) 138 p102
  | 4,23,false => f (g4<<<30) 165 p103
  | 4,23,true => f (g4<<<52) 148 p104
  | 4,24,false => f (g0<<<31) 172 p105
  | 4,24,true => f (g0<<<55) 152 p106
  | 5,13,false => f (g9<<<20) 105 p107
  | 5,13,true => f (g18<<<36) 89 p108
  | 5,14,false => f (g8<<<21) 111 p109
  | 5,14,true => f (g8<<<39) 95 p110
  | 5,15,false => f (g5<<<22) 118 p111
  | 5,15,true => f (eval% b91Nat "D]?`Tk9ZeIFfo|J&Y'.%pT2R`?F$8glebshQ" 40) 101 p112
  | 5,16,false => f (g3<<<23) 124 p113
  | 5,16,true => f (g3<<<43) 107 p114
  | 5,17,false => f (g10<<<24) 131 p115
  | 5,17,true => f (g19<<<42) 113 p116
  | 5,18,false => f (g6<<<25) 137 p117
  | 5,18,true => f (eval% b91Nat "$S^U5h}6&$he{ONVlGCHcZ=~EeVn4KcJ4{`I;vV]:Q" 45) 117 p118
  | 5,19,false => f (g1<<<26) 144 p119
  | 5,19,true => f (g1<<<46) 127 p120
  | 5,20,false => f (g2<<<27) 150 p121
  | 5,20,true => f (g2<<<48) 133 p122
  | 5,21,false => f (g7<<<28) 157 p123
  | 5,21,true => f (g12<<<51) 136 p124
  | 5,22,false => f (g4<<<29) 163 p125
  | 5,22,true => f (g11<<<52) 142 p126
  | 5,23,false => f (g0<<<30) 169 p127
  | 5,23,true => f (g0<<<52) 152 p128
  | _,_,_ => (0,0)
def data : Data := ⟨low,
  fun k d i => if k+d≤17 then Profile17B9.data.high k d i else high k d i,
  wide⟩
end Alias29.PairLite.Tape.P1.Compact.Profile28B9
