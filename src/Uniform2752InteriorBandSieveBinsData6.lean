import BinDifferences2752

/-! `bins(6)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 6`. -/

namespace Uniform2752InteriorBandSieveBinsData6
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 6 12034 "1F9_!7@PnC2^<crFAfwI4igrF00saOivR}z5uE@C0S5`q015#B0f_(%0T>R602GP<695>403d?^42J*(ga8=<tudSc`v3=)00V&l8V{~96c!T{78DZ}5)=~_6cUF32mld*01X2a5fc)e015#K4TAs-0SOF_01f~Pn*a|03cdgk0RaYu01^QK1&#m|ga8u&1cv}90TvXF02GA)Cj$fv5(9<+D2D($ga8zR03`wh3lWC^B!mDrkpLn90*L?-g8&bL0F?j*f&dQ&5dyC>4ipoE0*QeFfB+JT011Kua{>|*5upGJgaT0j5`h9Q?f?%001W|z01^TK0SuA=6#xr>02Yz}6#x^306&BP6o3K>kpL@!02ToU6oUX11_ucf009gUg8(Xp04V_x6N3OhkN_!=02Boh3lRzy2Y>((g#ax86M_H}1F$s?7PbHa00*%E1AzcF1F<y}6N3YI0umMyivS1(5f%{>6cV5S3V;Ha1ql-r4Ga;501p5Rg#Zu$3xxm?01KD^5&#N@022TT$^aAs0SpF#16~6R4F&~(0H2Hi82|-}02%=V3V{S_g#a4>1dae40uvDukN_M63j`7h1B(DT00W8uR)GK>0tpclgaB3m5{LjEfB-uH5rF_60ud4uhX6c^09u^@JOBcW03QGXi2xu13Ih?201yGPH-Q80ga8Bp5{>``fdJ%#1NWx@42J{m?Enw}4TAs?fdhbt1N8t6fCF8L02lxZhyWP?3xEI`fCeUq02+V-<%Iwmh6D<N1OkcxH2?~S05*dJ2!I0hfB<O#5`h35g9F(B6M_IY0uc)ef&f#C062sIRG9!cm;f9C3kng501g8Y3bQ%u1Rw<t2edg96M+YlgainI2b+Ze2mld*0~Uh^lbZkvfdmf>6cY&%5)2I%2^10$6MzH`g#Zx%3zz^B01AZw695X=02Cep3I+uh6cYgq2@(wp1qKlc76A<l2@Dbw1_cBZ5ekX`8vq21033n<H3Sq31qKt202}}ViU2tP1C0P4hyXjx03HAWi~t`10*wG50ku1W2lD_Fg$MM91P_M?_JIWprT`2A2N4N@01kix?B)Ov01brz5djShga8wQ1H6R*76AYOfC5m702u%aiU1mc0REBy8iND-fB;|s5`hEl01Au%9EAWkg8&?X0Xm5Q903OrfCLJN063KZ9DxV~fB`k202~3fJ?8`M0k=JZ2nC4)<AMu<0}~Py5rPL90TvQ~2n&q>3IGv+04Ik43V{RXfdlRW5eyB501yBRg#Zx%3xfa>0Spa@01^NRfd!6%0d<A|695X=02BZLfdl6S5)%Op3<-e)=ZgRu00fEv8vq1|02~1Y28{q54FL@b3<(Pn6A}gm1OpU{0384WjQ}2j0B-{l6AKiB03OHyJOTo^KZyg!f(Ffu2hji#rT_+p16P6u&wvNw;{XtW3MYjC5{m=K01Jcw7k~$4fC4*|02%-bi~uwM3WoqS01bc#x0?VQ0S6L+1Cz-BI03mq&<nc(2M&q=1_K8Ux<QQ#t%C=bfC}D(3#fnvmH-ru01AKuXovs`fdO}b0J(w(kAMpD0TL8|1E_@n5daH-1KxlNoqzz*j{p(?3Wfj^0tyxpfCATn064_}6aWc<4FmubfDIUc2akpT7Xtwb1qO-$8UO@}02=@VlK>n80SgKQjQ}_R1B(D100X)J9tZ&m3JVMq5)lo71BwFz6uU!-2T_6sT!sJ&h6^l#2`{4n3;+j#3=)9@ih>C;i2x9R0h-bP5P}J!ga8tN37mug6oUhbhX5CV19GGQ8UPB402=@bi~t-02Mz#%0i*&92@!w<w6y>n0lY=D18$fDYl#2@0lh_!189X03xW##ivS9P2MdV+3IGv?3ipBp-2fAS1aN`}5P|_1fCFfQ01|)$Xomn201|)&dx8U0h5!=)3X%X60TB{|1CY4@6oCfzg#Z_W2OR<l5)ps|$bbU(fdgoT02_k`0+s+AfCFfU033q@EQbNxfCHfm0~QPc3keYl5)Bj+kpLbL3JC!V3=<6$5)lRk0|WxTM~x1kjsr@92I-{(N`Vfofd+H|6BL602!Rl)*#HQH5c`h+3W5VYg#ZnL2Gpbg8UPB302_n@1b`3p1q=Za3knp001ko-!T|{pfC7?`02~4e2^4_=U;_~nze&{tE&;$viVh!(11Nz3tA_vzkrF+G5m*2Wfd;^V3Lb?LEr${|feM0w3PFbe5`h3sff6i<5;l<l6oCfp011HuD763-g###s5@Cb}kbwiafe1!{11O3B8vq2F033$_oPq-=g#o#Q0~vq{p@0K{fddSJ22}yUOO6etjRsVL0~G)fp#Tho0-A;c3W@*_ivq#`5`hMFy#Nr00``Rf5`_Z_gbAvH02hP}bEE(o01Aiz8-xZ9fD`M13n2gjg97e>1jm67)dLI@!cETt?g7J1iVYy40_Xq|jR}2{0_cJPf{Fs)f&m+V3f+eS-h}`Yi2}-o4Pw9m6om~Sf)0Fv0bhUu=!yUu00fEv8;b(kjQ|{n0f>MJECU1r#81ZzsD%a8p#sW)27!zM%76;%s{jy*1=NKA5|RSSgbcNk02+b?qKg8`gax>O1O5d86A~1~QO5|%0|ySqQIZTGf&yoj2)%_9!vGS46VjvtsDc4v01Jo!BmfGA027M^h5!_T5BRtM6paF?f)~sI4FQk>sEPm^0|XWf4S@k>fe&W|1_T8I$5WyUsi6}3ga}`U1x<?uRm}hpiU?nW01}G=i+~Adf&dqV2yBV~8ifLIf(dv60mxOs0&oKd4#`!Z3nGIOJdhGbgaT@Z1m?d2YJv{jfdVeI02Gn}YJdl#fdNE;4wrxcZ-NK0f(rNo1IkyU3ay|7*@g$B`U<U)0yKgP$pZ=j%UQbuGy?|?%vqlbD1-!}kr2$52SA($NsS69kpL8e7^8s=im(6_fCOTN0VIJ8?*YwQuL-x648gexw}KqXssIp*2JM9b{ecL&0}27oU9|!I0|ySzU7-m#mIj`>2{(fs(Sifjfeb~B02F~1$AJU$n*bDo0po%L27?lF0t3)rq6pB70ppYoysQY&w*&8k4k~~QVS)h10nuTz7*qk$VVekChyl%z3mBaUT#pUoga}-R4cLPL&4L63i~tmY6zqWk&4~aMgA~ex8{-261=C}r2mPQ8QilqNga8Pv2hExacmM!}5nclU3e;t<0i*%dWt#_<qyeOb00^rAq=g5&j0JLn1BHbW!i5#Q0oG^72S23|?4b#*004#$?E%+ms{wlf*lC~!<B|mNhYNeG2IGhUdxQ!6g##ai7d`>mYp@29lM4&229cBjRsq^=rvXv{+ij)>K934_j|M)T2rPgPb%zQ?0o-r91?iCjp_2?Ak`zS&-EpEO3<2J8v;~xl0(F7{KavgbhXcR?-*d<XLW={Ej|i;+;B}q=`vKu~rUdJe2yl%Id4mV?feyU^;&-|Po0|aX0pod^0M!BHd8PzKj|X^z2Wf)=t^wtHy9$ep44DDueU<>T0q1?N3FL<cD*@<#t_e|%4K@Mkfsz230qTLK2(X3-aRKXtm>bQP0UrVEg^mDz0qup78bXi(0|D-bm>Bnq0B8a4iHZPZ0q}{E7k-5U&H?d@lL7>V08Rn&jfMb90rQQD6ySmcKmqiRgb^@^AXEYMk%9m(0rruC0;GZjP679mg#fz(5&4yY2m$")

theorem good00 : goodE 6 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 6 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 6 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 6 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 6 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 6 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 6 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 6 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 6 rows 2 2 = true := by decide +kernel

theorem rows_good : good 6 rows := by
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

end Uniform2752InteriorBandSieveBinsData6
