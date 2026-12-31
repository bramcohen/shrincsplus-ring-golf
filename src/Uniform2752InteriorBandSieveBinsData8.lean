import BinDifferences2752

/-! `bins(8)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 8`. -/

namespace Uniform2752InteriorBandSieveBinsData8
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 8 9985 "1F$s?7^naO2^<cxHx3jQ4igrF00saOivR}z5uE@C0S5`q015#B0nq>q0vHYyga8TwvpJjrAOHuI00R%SITRKX6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01CbU5CH)Og#Z!(0R@%-6aWOM02KfO$p99H00{vF41oX`0s^%=fB~_C0+xXSjQ|pg011KufC3T|5uX4HgaP(}01bcu2krn50ssvGga8r(009h=02KfWsQ?xL3e5l)hX7}R02u?eJq{MO00IC9ssIB6w>=aSg9A(g5*8AR00;#U77-H^5}*JI2nh`q2@@0z3=xF@4*(2>01yBRg#Zx%3zz^B01Acx695Xz02BfN3<iM%ZUYPr1_gispNs$*00oKw8UO@}02=@Vr~n)Q1B(D100YGU9*+PI0s^={fdh(!00aOMkN^b%5fXy~lcxX-hXac301yBTg8&hO0`i6c6@UYXi2xV?3y1(201Kr68UPB402=@b!T=nM07e11LE!_Q1G+&J6M+Wggad_v2JD0Y2!I7~fB*!82IQLn3V{QR3=|Uy5fTgy76}v*5fgv|i-iCY01KD^5&#N?022TT*8mhA0SX2M78DZ!3<(kq3k3!d3Kjtk3keJo69xqY6cGxF02=@VrvMxP1Bw7000YSY9s&ZpLxTqm02GA>4u=Dcg$EFV01E&SrT`2A2N4N^01g2M3FZJ001brz5djShga8wQ18s!>76AYOfC3VU02u%aqyQQK3W)$401Cta909yV+XHI>y+wit0Eq)(f(lUt6A}~=7J>oF01|))28{p;01<!yCx-wEfdgfM18f2j3=M?<5C98>01*HSg8&i%3=N0?5&#K-3WI?F`Gx=!01DRt6aWE%17!sg69Ekj34sG;ivSt`1d0F~00f8t903IejQ|`C0SyWa2@4Su5(WhX0~Ct@9RLHW03HGYzDJ7#M}P=%j0VpD5vBkJhyv#V2NVf_2GrvK5P=Bhg#Z$Z14sZ1g#Z@;00Dpj|C9h401J!&Gyn>R05t#&fCja-02~3oNze*61_urn2M)kVjS47(29<ybS%eBBfCSP26pa81fCA`<01ANtGk^fCf(DHQ6A=j#6o3OLg#Zx%3xES&fC<5X0L7005&#N@022iY77+;&6M+CY#Q+q53MT~<3=|Rz5r77bh5#1>0SW~MiU1k_1d0F~00ff&90LIh3IvS+H~<5S03Cn{)CUO)3k(wy5e<O@3IhTZ!Apw<QGg3mh5!nN395ky@uL6?1P2rm5)**~3W5jpi2x9R0bbGo5P}F~ga8tN2wsE$6oUf_hX5CV0`jB)8UPB402=@bi~t-02Mz#%0cZyd2@w(#6v9o-0`3C`4#Q240_cSe27(ECivS9P1`CM*3IGv?33Y-58Gr%n02G1-5P|^IfCA`)01|)#=!XCj01|)%w}JxHh5!=)3X%X60TB{|0}#0Y6oCcyg#Z_W1|0$k5)ps|Jb(hTfdc4-02_k_0+s+Afdc3d3JC!V3=<6$5)lRk0|WxZPmK(ojsnVp1?i;%%7F}@fdzB{6BL602!Rf1*#HQH4!Vy33W5T?g#ZnL1=OPe8iWF_0tyKffdME35fa5w#{#Yc2M)$jiVPi#0;qujXNLd^ln=N75rGJ(fd#;U2%d!xsD}@+fe8YE2*HN{5`h3sfe)vN53!K|6oCco011HtsI>qTg#xIB58Q+Wkbwg^fd?Le0;q)m8-xXrfC%S+0>^;@j)DbO0moC03#W|*R)PYT01=@841@w4h60R=01%4;L;w<j1$Vsw5QhSIg#Z$T0*r(Q^n(BwgbN{x02+Y;ae)KYfem5<3=_yz!2)pu2M)<qiVGv50&4&gjR*je0&9W+KZ*ikf&kcn2^@z4VTAw_i2_ZA3uVFp6odr^ffkm5490;1Yk&X-1_==X6A}#+f&|+E%2&q<uZ0BLp#o2U2(F9*Pk;$FtpE^>0#AVi+l~S?fdKe|32p)b%UQbuH3J6@%vq8ODuMy-mIp_L5X%4(gAm%J0xyCAApi@A03-kkh5!?b1dsp}f(?SZ02GG-Bn1To1_RAoq6xX75DJ6_?}r3iiv(lM01%1>?}P#U011H(+XD&#&Rw+u{R0OM&t0GiIfD;VkPlsi0r!Uk`o979f(&zk0lTLF6o3fa0SOU+10;e7{Q?8fU!w@ppab`Y21ecp(u4ugf(sx63IWk!vjNQk(qW$nUW5bAkq!cu1@oK*{EY}+kpL8f6xWOhHirQ6femy4(_^m(|CI`hxd;D&1KR)zivSRf0jYulZ-5mF0n}x$0i^-eWuXU{mIZjb2bh8q{(=KafeI;(02GD*+JX-S0oG@t2SJMgk(3NHtOr4w3-ka0hY#@q*J-O1Tmjf=n+E2H0ez4ODV+x9j|+E%2IhwgY=Z%5gAq1^7fk~M1=(w(29=-+_=gCoga8Ps24w&Mg$^nL0orY+0aF3nZJP!{qybZf00^N0Q-u$og94}l+;7JP@u?2O004vt^8*V3-EpG<D*@hdpar0p1OT56{(=dHg#j4>-*d19P?QM-o(Bm74GiFQp8){@;dQ12{ErBNj|BXO2rL2Ocd!JjlmZ-%3D^PSd72;C0pxkJ1XPCw;DiN}0p)wb1PFx&!vW@fmH@K>=Y6jOw1@zy0qB3D19F%NQ32_Jk^q?j>Vc^PB7_B40qcXJ2sw=ag8}S?jsSlF?S-5VG=~Mv0q%#G2OWz5X#wwviU4H+@QIQQYK9410r88I7F~q^PXY3ch5$<e^Nork2ZjU@0rZcA6V{3VIRW*Nf&euE_K|`FhJ_2W0r!)I04M?x`IUhWPX")

theorem good00 : goodE 8 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 8 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 8 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 8 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 8 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 8 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 8 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 8 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 8 rows 2 2 = true := by decide +kernel

theorem rows_good : good 8 rows := by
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

end Uniform2752InteriorBandSieveBinsData8
