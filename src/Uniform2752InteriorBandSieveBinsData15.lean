import BinDifferences2752

/-! `bins(15)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 15`. -/

namespace Uniform2752InteriorBandSieveBinsData15
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 15 4391 "1I1Ae7@hzE2gg$m6c!E>7J>i<01}G;2LKVB00;pG3C#cs0RRDl0Ez$<ga8cz$W@#G!xIM>4hP9q6c!T{78DZ}5)=~_6cUF32mld*01X2a5fc)e015#K4TAs-0SOF_01f~Pn*a|03cdgk0RaYs01}1(2?zxY1PcQS0?Jo_0S1Esnt=h401}D-34#HH0umDuo&XDl0ZV}Z4S)a#?f?%001W|%01E~T3ku6w4i>fm0tW{c4hPIx6cd91?*bAQ5{m!`1rZhz6BH7l015~R4HgL#6b%d!g#Zr#421v?01Jfx5daIA01^NSh5!=)3d8^u5CIGg1_cQd6cG{&1PTKJ&0B#1{Dc4m01}V@1pyHfg8~Jo01Sr#{Nn%+g#ZYJ0r&yVUAF=D1J7L)6M+NYgaO@w1LuSQ2!I0ufB*!81K*nf3V{LS3=|Uy5fTgy76}v*5fgv`<Aneb01KD^5&#N?022TTy8sjr0SyZY3=$It1q2ik3IhVrUxNeQ02GA---iM0g#+P&01E&SrT`2A2N4N^01g2M3Elt@0RRDk0T}_&VY30w0n%ZD1Hp*_%7O*81QQYz5f*{~^8gZn1ILX33IGv+04Ik43V{L6fdSP55eyB501yBRg#Zx%3xfa>0Spa@01^NRfd%J*0g{FQ695XP02B}b4GIhi3lS3%1_cBI6av#@ivhZT1bmDGp#Tx400xKwS^@_Y34jBp%>WR90jdNG3<}g`tp#cW2M*O`jRj|e1AKr4q=W@xfC6~{6pa81fB|NR01ANtrhov4f&+8}6A=j#6o3Jyg#Zx%3xEOKfCT`60H2Ql5&#N@022iY77+;&6M+CYi2xJ`0SO8V3=<L&4S@lY0|FG*XNv<&fCc7;01Ac$1c3xBqW}y92NV$!6M+Gef&?##01$xyvZeqK4hIeZ4FL-Z3<(hu6BO5Js{wui*lCXeeuW0xf&}-A01ATxABg}801=1;@_+$`fB`K46oLaJf&ip|0e*u35`Y1IhX4`)5`Y4Mf&prV022}l777Ug3k(wt6cP~z1p@>E*=vmkn2rHzf&&qy0cwE;nSlbV0TUF100@BxoSgs&g8^Cs3JDZ}0Gb04654I20agLqZHfj+ivd=F0Jnz#3X}*t01<%%YJmd;fdpWM2rGvOG=T)ffdqqy01^)i5eW(b3=$0#69fhY1Ke+p1^0~ttAYVc01=@841@s@h5<o}01%A<F$xR|0SOTb6cZBNaiak(0p4+n1*f3_EdUaY1O}1;Er9@>f(4!r3=0Vo5ef|f6BGpo1Owl5#|2o80$hy&3kV4j6A}Rm6ySBA0S5u$b&>@Lf&j*r1CN3Tkb(oPjsi4?0Dgf6PXXe0q6E942nU7(QG@~TfdJ$M6bk_g<9V9^;Q{1%pag4!2bq!wqlW-$fdJ6~<$I$9BANlfhXUJx0LXv^L;>b~mk3S)=Y5|8)Pw=5hX%ZX3IYQY5e*E30JQ<=f3^daf(90V2HOSz3=Inb>4B2~qXFuHp#w^S0#b$u%?1hq1qKA`gRBD+0S5qu2PFal?1hg2i2?0}mIBO(1H^*>e**>u?uVEMSBn9s0}KuCiHiVh0q}{E2Em5_-~sWAlLkwL1_lB0jfM^=0rQQ93;%@;?t%nC0t)nxgaIIm06GEnk%9m=0rruC0v3S)E`trL0r!)D04{|9B?I}D6BL9EhX")

theorem good00 : goodE 15 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 15 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 15 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 15 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 15 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 15 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 15 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 15 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 15 rows 2 2 = true := by decide +kernel

theorem rows_good : good 15 rows := by
  intro eta' he part hp
  rcases (by omega : eta' = 0 ∨ eta' = 1 ∨ eta' = 2) with rfl | rfl | rfl <;>
    rcases (by omega : part = 0 ∨ part = 1 ∨ part = 2) with rfl | rfl | rfl
  · exact good00
  · exact good01
  · exact good02
  · exact good10
  · exact good11
  · exact good12
  · exact good20
  · exact good21
  · exact good22

#print axioms good00
#print axioms good01
#print axioms good02
#print axioms good10
#print axioms good11
#print axioms good12
#print axioms good20
#print axioms good21
#print axioms good22
#print axioms rows_good

end Uniform2752InteriorBandSieveBinsData15
