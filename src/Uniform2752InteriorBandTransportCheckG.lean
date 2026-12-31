import ImageStreamCodec2752
import Uniform2752InteriorBandTransportCheck

namespace Uniform2752InteriorBandTransportCheckG
open Uniform2752InteriorBandTransport Uniform2752InteriorBandTransportCheck

set_option maxHeartbeats 120000000
set_option maxRecDepth 100000

private def reshape (w : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | h + 1, xs => xs.take w :: reshape w h (xs.drop w)

private def matrix (h w k : Nat) (s : String) : List (List Nat) :=
  reshape w h (Alias29.Streams.decode s (List.replicate (h * w) k))

def JG : List (List Nat) := (eval% matrix 130 40 2 "002|~5B~%I0sjDh06zd901p5M08kA90{~DB4gmoE0Db^I03HAi00sa8WI<Q}uK-YBp#lB^Kr<i!y#P=F{sl-gzW`7u{{emhI5Q{!NI@U~KpVjTP@e&iap3^IG&3*&NS{C(!vIh~yU_taAOHaU$^h`c08q04pdjM_UMw>>06<Sb8^r)n0KVD*Kp=SleaZmvzW`9P0H7e_04^jmKmb5bI2*?RPyk-q0YD&m06oe8@V@|1vjCtV;{X;&7(`Dn8_57r04~}AKp=Sl9m)XkzW`9d0H6Q>L{BP@01DUu@E~0P4axwZd{2Gfy#P=%1H}MPiw2Or0Pu?kfV}`viwUs308otyu=M~?AS(a`bv=AfEC8zk;I{x!aG!r4d{2uDP`3b3Tfclye{X!B!T?aq0H7!vd{3qX5Pa{x08q;SpfDSJPo@O0eDAyfP|E<II2(LVrUg)Z@45g`%K)H28^HkZK<#`_s0KiNKezx;K)b;JpsxV%nFf%2@3sI?tpSj!29O{f00h1OP@e#xP(geEe4mX6(8mB!u>hd20x%!|Q9nwJr4k@~pR@o_sR{r{4WS6YC;&)Li4z{N5^#J^suN&+KYX9V08p<K@Gt;K?}ro)u@nG&PtpO9rxXBvKePbwr2tUN0pNV^!~x*H08rZjkiP&>vjIQ=08H<N6;81gkbF<n0g$H^kbOV20Pv*%P|E?}eDA~o;J*M++X0Zj0pNU}oCvH)?}HZJu@@kGPu2mDrxzf7KePbwr2tUN0pNV^!~x*H08rZjkiP-oe4m^FLP+m{7;cppz`p=c%K?z37_famv;a`G0YJY1P_qD_NbiFWl9d(UzW`9n0Pv?7P^SR!iw{r$4axyPzW`9(0PvX(u(1H}uK-Xe;l}`=GZDoAP=g?j#Q;!=4RF5!kckuWzW`8)B%Z$j@F?xO08pnIK!3l)0H8B}#Q>nS0gy-lkrYs!6A-f(Abd}@7+`!)wiy6?PqrFBd{3qvAO")
def FG : Fast := ⟨JG, LN⟩
def WG0 : List (List Nat) := (eval% matrix 64 32 1 "2qrx=K0G`C0XifH03##^AOj!=APXP|06ZiI045{{tpFf64?rIUGkrWfKR_@aAP2Jm5D7v=Iz1*mBRoSza1Q}UOE3>07f>H44*@WKKp!9nFb}N&AOTEHFb@GuPcRPwMoBOa0Y^$uA0P)%A0P*CA0P*OAF==t0a8_b9|Aose?T7~2QUw<03ZQYSTGL(S6MI*0Z>yg4*^kBP#+)%P#+)%a33HCd>{V+5dQ!Wt^g1LTwi=20zE2#Kp!9nFb}N&AOT=vFb@G?V=xZ^T3s*?0b5>BA0P)%A0P*CA0P*OAO8Rl{{RsG01*EG5dQ!W{{RrC01yFYXM7(5Jtu)cA0P)X4?rI")
theorem cG0 : chunkOk FG.joint true 512 WG0 = true := by decide +kernel
def WG1 : List (List Nat) := (eval% matrix 64 32 1 "4JIZhCp<i6W;!}1CL<#t2QUu-U|=v0AO|oH0cdD24*_XuFb@G_WH1i_Wo1wwAO}z%AO~<CAP0OOd=LKs5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W0c>o1A0z-kA0P)X4?rI")
theorem cG1 : chunkOk FG.joint true 576 WG1 = true := by decide +kernel
def WG2 : List (List Nat) := (eval% matrix 64 32 1 "045{=3442NY&tq7CL<#t2QUu-XlO7GAO|oH0c~wC4*_p)Fb@H0YA_E0Yim#+0d8(kA0P*CA2<(uAO8Rl{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{Rrm01y")
theorem cG2 : chunkOk FG.joint true 640 WG2 = true := by decide +kernel
def WG3 : List (List Nat) := (eval% matrix 64 32 1 "045{=3wwKQZ8|z8CL<$mZvOxf{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{Rs62Ot4?d7S_t0dR0A4*?q+U>^WFBme;<BrqQ!2LW+$C=UT8B`_Z#2Ou8")
theorem cG3 : chunkOk FG.joint true 704 WG3 = true := by decide +kernel
def WG4 : List (List Nat) := (eval% matrix 64 32 1 "2Rb@>dL$%pa4-h}ad9XI10^MGZ7>H1Zf-a@dU_%vARjOXARj0P0V5+IA20_X9|bivdU_!tARkZ%ARj0P0YO192S68KCj~JvdU_xrAP@Bb2n8-KdU_up{{RT}00;#uD|&h!9{&Ic{{RU800{8_2n8r8dU_ol{{RU800{p82>$>G{{RU800{p82<ZR_")
theorem cG4 : chunkOk FG.joint true 768 WG4 = true := by decide +kernel
def WG5 : List (List Nat) := (eval% matrix 64 32 1 "2PP(ZdK?^Za3}`>8yheO{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01)v9Faa7GqW~ZQ7#MILI2SkvI2R}f")
theorem cG5 : chunkOk FG.joint true 832 WG5 = true := by decide +kernel
def WG6 : List (List Nat) := (eval% matrix 64 32 1 "2PP(ZdKegRa7YIM8yipuAQuC2awjJ+2QU{f4=4v{A1DWWAAAr001*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*8KzyTE%qW~Z%2WTGw78Xz+0T~%U9{")
theorem cG6 : chunkOk FG.joint true 896 WG6 = true := by decide +kernel
def WG7 : List (List Nat) := (eval% matrix 64 32 1 "2`DIfdJ_|Jaw#b=2Ph8#7Z)%OC<ibf19NjKDli8yA21In2WTHC2Yes@01*EG5dQ!W{{RsG01*EG5TpPQ0T2+Q03av_XdeL)5l|li6cj)o2`ejldJYbAb1W<{2Ph8#5)v>EC<ibf19WsPEieZ#A21In2WTHC2Yes@01*EG5Uc<Y0SgPG03av_XdeL#3{W2d4-Y^e2`(;rdI<@1bT2P32Ph8#4Gl04C<ibf19f#UFfa!&A21In2WTHC2Yer}01yEN2BQEVC<kaC0S5<A9{~yqKpzP)F?xCg1a);XGB5`y4*>`WFb^mPFdqYUb~7_D2QVKn4=4v{A1DVn9|bftdU^!~Kp$8S2{$)-dIAD=b~ZLJ2Vf5caBu<wcXu!sU<U^|Ie2&j1AKfi2Ph997f1&MJ3DxI001BhKnEZLAO|1|I0p")
theorem cG7 : chunkOk FG.joint true 960 WG7 = true := by decide +kernel
def WG8 : List (List Nat) := (eval% matrix 64 32 1 "2Rl1>cmM!;dO!yt10V+=3pfV>G&C?5KnFM%I0pfDcQ6-72PhW-e0(Se1v4{ucRxQc7bpi%4+U^=Gc$H}Fb^;XXb%ZOLV9{8CU$m1LvRlPNJuabC>KZ{C<g&BFhCzD2Ph9v9|3iBFdr}nC=VzXC=WOv0ZdFV4*^Y0Fb@GnMlcTnM@LW}C<jO%C<kaCC<lBWumBJNQc`>$0(vbiKp!XvC=XB{0d#aQA20_f4=5KX4>%tIR#q?%0asTr4*^h6Fb@GyQBWT!2S^_%2WTHC2Yes@01*EG5Uc<Y0bE>s9|C$RDnK772Ph9v9|3c7Fdr}nC=VzXC=WOv0bpP-4*_9eFb@G*S}+d*TU$^cC<jO%C<kaCC<lBW{{RsG01*EG5dQ!W{{RsG01%`A5CLXpd>;aOCnrE3C<iDHNFM")
theorem cG8 : chunkOk FG.joint true 1024 WG8 = true := by decide +kernel
def WG9 : List (List Nat) := (eval% matrix 64 32 1 "2`49Va%N_FdL||?2Ph8#U|=v0C<iDH0cdD24*_XuFb@G_WH1i_Wo1wwC<jO%C<kaCC<lBWd=LKs5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5d8oU0c>o1A1ntrA2<g{9{")
theorem cG9 : chunkOk FG.joint true 1088 WG9 = true := by decide +kernel
def WG10 : List (List Nat) := (eval% matrix 64 32 1 "2PP(PaBOUPdPoNWXlPIe0c~wC2LW$yFb4r@YA^=@Yim#+0d8(kA2<hCA2<(uAO8Rl{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{Rro01y")
theorem cG10 : chunkOk FG.joint true 1152 WG10 = true := by decide +kernel
def WG11 : List (List Nat) := (eval% matrix 64 32 1 "2PP(PaBXdRdMF10Zf-CK{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01)p7Fdz+`03aX<Fb8NK0XjM$1vno8ad9XQAO%Pt")
theorem cG11 : chunkOk FG.joint true 1216 WG11 = true := by decide +kernel
def WG12 : List (List Nat) := (eval% matrix 64 32 1 "26}pKZg6mVBme_#ZE<lZ2OtF?2`C336(AWP1u!20CMGZ+0XjM`A1DtfA1Dt%A20_X4>%t%2VfsK4}2g001*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5X=A&")
theorem cG12 : chunkOk FG.joint true 1280 WG12 = true := by decide +kernel
def WG13 : List (List Nat) := (eval% matrix 64 32 1 "3wnBPZg6lWCVF~pZ7>J_01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5b*~f0cvWa03bLASRVmvYfv8nZ*NE+")
theorem cG13 : chunkOk FG.joint true 1344 WG13 = true := by decide +kernel
def WG14 : List (List Nat) := (eval% matrix 64 32 1 "2YPyFXmD^QCO`)PY-~^mAQu60a!3at7f=UC9|0#PP$x(aC<lBG{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsF2EYMiWTOBeC<kaC0cB-S9|37;NFM")
theorem cG14 : chunkOk FG.joint true 1408 WG14 = true := by decide +kernel
def WG15 : List (List Nat) := (eval% matrix 64 32 1 "2YPy7U~+OMCNKvDCntJ(W@a!CC<iDHAQu61b0`le2QVKn4=4v%9|0;VFb6mvNDn9n{{RsG01*EG5dQ!W{{RsG01%}B5CK|RqW~Z%2WTGwTU$^c0byZK9|2ZYFb^mPC=UT#TrdwP2QVK2baW^WC<ibfFb^mPSRVl`EieZ-A4m@<2mb&N{{RrJ01yFCP@@1KC<kaC0Z~y<9|2caP#*zIOfU~92Ph8#Qc^GvC<ibf0d;jK4=4vPA21In2Us5gFfcF&I3Gw4C<n0s5CKL;qW~Z%2WTGwM@LW}0ZmO%9|1x_Fb^mPC=UThNH7m52QVK2c6KNaC<ibfFb^mPSRVm1GcX4@A1Dt2Lqkv>SPun1KX!IBG%yEX4+U^=KR<VOFb^OHFds+{1$cM>0DOEP4=4vP7f=T%7a$8j2PhXH3qS_")
theorem cG15 : chunkOk FG.joint true 1472 WG15 = true := by decide +kernel
def WG16 : List (List Nat) := (eval% matrix 64 32 1 "2Y7e@0D5{mJ2(d*10V+=3qS{*03Zi<cLM`@dO0~r2Ot+92LXJ1Fb5zH1p)$kdN(&{2L*6&H#c^6C=UTPHZTWh4-EtadU`W6c6J2?dU`Z8U=INZ2rv&Q7XdLbFb7BvI3FknU>^Z>bto4BGBPj+C=VzXC=WOv5eW%;dN43`bqWf4dM++?bp{474*>@UFb_B%C<jO%C<kaCC<lBWumBJN4Gp6JASef59|3f9C>H@QFE9rv4=5KX4>%tY4i0*HEiH6(4-a~JD=Tz#3kxt00SpW<4>%tv2S^_%2WTHC2Yes@01*EG5Uc<Y0TL3U03av_U>^Z<b0`-9EG#ewC=VzXC=WOv5fc-7dMYY&a}*SMdMGG!a}W?P4*?MoFb_B%C<jO%C<kaCC<lBW{{RsG01*EG5dQ!W{{RsG01%`A5CIn#qW~Z%2Vfr")
theorem cG16 : chunkOk FG.joint true 1536 WG16 = true := by decide +kernel
def WG17 : List (List Nat) := (eval% matrix 64 32 1 "2Xb;37kYXrDKG~GC@6Ar6B95GC<iDH5f~VHdM77xav2$VdL|}vaupRY4*?byFb_B%C<jO%C<kaCC<lBWd=LKs5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5d8oU0UH~m03av_U>^")
theorem cG17 : chunkOk FG.joint true 1600 WG17 = true := by decide +kernel
def WG18 : List (List Nat) := (eval% matrix 64 32 1 "2XJs38+v*sCO`)P7#L6or2rrS92`&=0U8=`A2<(uAO8Rl{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{Rrq01y")
theorem cG18 : chunkOk FG.joint true 1664 WG18 = true := by decide +kernel
def WG19 : List (List Nat) := (eval% matrix 64 32 1 "3vh578+v*sCU9^Z954r14+R|^dU_}*{{RU800{p82>$>G{{RU800{p82<ZR_1s)!HdMhjc00{p82>$>G@c;+~A0K*pE-wE72=xF61t1`LdNDEe00;+dZ6P6gdNnm54{!${9|1u@Fb8lS2X1a7BYJu`I3OP|2Lo|&A|faUARjOX")
theorem cG19 : chunkOk FG.joint true 1728 WG19 = true := by decide +kernel
def WG20 : List (List Nat) := (eval% matrix 64 32 1 "32tsBC3<=~I&Ez*2Lo|&BqS&Y0dR0I2Phu_CMGZ+AO$cVC=VzfAO$EN0V5+Y9|C)OCL{nL4*?q+FdqSVc`y%HA2<(uAO8Rl{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{Rrq01y")
theorem cG20 : chunkOk FG.joint true 1792 WG20 = true := by decide +kernel
def WG21 : List (List Nat) := (eval% matrix 64 32 1 "3~p{CBPJ#~I&E!xdnP0R{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01)v9AOUJ>qW~Zv2XG$&Yim#+0dH?m9{")
theorem cG21 : chunkOk FG.joint true 1856 WG21 = true := by decide +kernel
def WG22 : List (List Nat) := (eval% matrix 64 32 1 "3}|R0BPJ#~I%sHndnP0R0c>nA4<H9H4?rIQJUmbzFb_x{0VgLw4=5i<4_F_35B~rV{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W@&?cWWMrcNARq^D9|2`$P#*zlX;2>")
theorem cG22 : chunkOk FG.joint true 1920 WG22 = true := by decide +kernel
def WG23 : List (List Nat) := (eval% matrix 64 32 1 "5nx~=BPJ#~I$&TtJSQh6CT3<Z4<H9H4+mmkJR?0OJvt-@20Vc$Jtk*nFb^aLEDuN@0e~t%4=5i<4<rZw01*EG5dQ!W{{RsG01*EG5T*bS0bN?703aj>Y##w$TTmYXV_{Gq0a#Wr4<rXH4*_3XFb^aLt^gnbe=R@{C?7}<BnSTh5dQ!Wt^g1LQ&6J-AS4HD9|2TRP#*zVS5O}TPE0TlBnK=H0aa2k4<rY!03ZQ=FhCC|A4m@*2eJSV0ZB%q03aj>Y##wiM^GODPfbuC0YpMD4<rXH4*^R^Fb^aLt^gnbeKSB0C?6;f0YyVlA6O3sKtDVqJ~SW?BnPqp5CH)IAOj!|APXP|AOj!=C=W0nKo2+{AQL1903%o*")
theorem cG23 : chunkOk FG.joint true 1984 WG23 = true := by decide +kernel
def WG24 : List (List Nat) := (eval% matrix 1 32 1 "2LS**CO$MgJR}DIIwS`GBOnJL10V+=3nT{sJR}DICI")
theorem cG24 : chunkOk FG.joint true 2048 WG24 = true := by decide +kernel
theorem certG : Certified FG true := by
  refine ⟨fun z hz r hr => ?_, fun k hk => ?_⟩
  · rw [mem_residues] at hz
    simp only [↓reduceIte] at hz
    by_cases h0 : z < 576
    · exact chunkOk_spec WG0 512 cG0 z (by omega) (by rw [show WG0.length = 64 from rfl]; omega) r hr
    by_cases h1 : z < 640
    · exact chunkOk_spec WG1 576 cG1 z (by omega) (by rw [show WG1.length = 64 from rfl]; omega) r hr
    by_cases h2 : z < 704
    · exact chunkOk_spec WG2 640 cG2 z (by omega) (by rw [show WG2.length = 64 from rfl]; omega) r hr
    by_cases h3 : z < 768
    · exact chunkOk_spec WG3 704 cG3 z (by omega) (by rw [show WG3.length = 64 from rfl]; omega) r hr
    by_cases h4 : z < 832
    · exact chunkOk_spec WG4 768 cG4 z (by omega) (by rw [show WG4.length = 64 from rfl]; omega) r hr
    by_cases h5 : z < 896
    · exact chunkOk_spec WG5 832 cG5 z (by omega) (by rw [show WG5.length = 64 from rfl]; omega) r hr
    by_cases h6 : z < 960
    · exact chunkOk_spec WG6 896 cG6 z (by omega) (by rw [show WG6.length = 64 from rfl]; omega) r hr
    by_cases h7 : z < 1024
    · exact chunkOk_spec WG7 960 cG7 z (by omega) (by rw [show WG7.length = 64 from rfl]; omega) r hr
    by_cases h8 : z < 1088
    · exact chunkOk_spec WG8 1024 cG8 z (by omega) (by rw [show WG8.length = 64 from rfl]; omega) r hr
    by_cases h9 : z < 1152
    · exact chunkOk_spec WG9 1088 cG9 z (by omega) (by rw [show WG9.length = 64 from rfl]; omega) r hr
    by_cases h10 : z < 1216
    · exact chunkOk_spec WG10 1152 cG10 z (by omega) (by rw [show WG10.length = 64 from rfl]; omega) r hr
    by_cases h11 : z < 1280
    · exact chunkOk_spec WG11 1216 cG11 z (by omega) (by rw [show WG11.length = 64 from rfl]; omega) r hr
    by_cases h12 : z < 1344
    · exact chunkOk_spec WG12 1280 cG12 z (by omega) (by rw [show WG12.length = 64 from rfl]; omega) r hr
    by_cases h13 : z < 1408
    · exact chunkOk_spec WG13 1344 cG13 z (by omega) (by rw [show WG13.length = 64 from rfl]; omega) r hr
    by_cases h14 : z < 1472
    · exact chunkOk_spec WG14 1408 cG14 z (by omega) (by rw [show WG14.length = 64 from rfl]; omega) r hr
    by_cases h15 : z < 1536
    · exact chunkOk_spec WG15 1472 cG15 z (by omega) (by rw [show WG15.length = 64 from rfl]; omega) r hr
    by_cases h16 : z < 1600
    · exact chunkOk_spec WG16 1536 cG16 z (by omega) (by rw [show WG16.length = 64 from rfl]; omega) r hr
    by_cases h17 : z < 1664
    · exact chunkOk_spec WG17 1600 cG17 z (by omega) (by rw [show WG17.length = 64 from rfl]; omega) r hr
    by_cases h18 : z < 1728
    · exact chunkOk_spec WG18 1664 cG18 z (by omega) (by rw [show WG18.length = 64 from rfl]; omega) r hr
    by_cases h19 : z < 1792
    · exact chunkOk_spec WG19 1728 cG19 z (by omega) (by rw [show WG19.length = 64 from rfl]; omega) r hr
    by_cases h20 : z < 1856
    · exact chunkOk_spec WG20 1792 cG20 z (by omega) (by rw [show WG20.length = 64 from rfl]; omega) r hr
    by_cases h21 : z < 1920
    · exact chunkOk_spec WG21 1856 cG21 z (by omega) (by rw [show WG21.length = 64 from rfl]; omega) r hr
    by_cases h22 : z < 1984
    · exact chunkOk_spec WG22 1920 cG22 z (by omega) (by rw [show WG22.length = 64 from rfl]; omega) r hr
    by_cases h23 : z < 2048
    · exact chunkOk_spec WG23 1984 cG23 z (by omega) (by rw [show WG23.length = 64 from rfl]; omega) r hr
    exact chunkOk_spec WG24 2048 cG24 z (by omega) (by rw [show WG24.length = 1 from rfl]; omega) r hr
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lN0
    · exact lN1
    · exact lN2
    · exact lN3
    · exact lN4
    · exact lN5
theorem valG0 : fast FG true [[316353, 101263, 3, 121632, 82526500300, 13, 146497, 2, 130672314918, 137214365097], [874393242357, 7, 4, 878998, 3, 224114513291, 816850686149, 2, 1091806279135, 938586591586], [976437, 1000398563207, 628656, 5, 535925287456, 9, 633287920698, 163123608888, 13, 10], [15, 82223, 690709568202, 734377, 1004150004957, 2, 994256, 144586432794, 9, 624684270448], [763081052958, 14, 352422, 1082834681208, 6, 271246, 872941858691, 1041250, 5, 842309], [612248531039, 837021234693, 4, 5, 7, 26771974634, 382400, 591251, 4, 774380], [702512086289, 1, 822878, 836719, 217133, 839789, 6, 6, 340374, 10], [223564109917, 4, 154728348154, 12, 8, 763706, 257618, 15, 1007461, 654001], [4, 10, 1053404109722, 451070761459, 323676262197, 655103241765, 201276448402, 574861820150, 782401487942, 10], [428863775114, 12, 501666465533, 15, 60775, 8, 543528, 11, 732995, 168900], [3, 15, 10, 15, 1052275183668, 187445829375, 1048828090529, 13, 190406711545, 1019607362558]] = 836542250850764 := by decide +kernel
theorem valG1 : fast FG true [[178088, 374344436305, 0, 14, 1043592467606, 772825538282, 4, 0, 226128630853, 954080817032], [6, 8, 9, 715483299597, 878733, 1, 285622407349, 40847488409, 384005, 329849925446], [4, 252364, 713229808074, 1063242526785, 1, 6, 88497, 14, 970934775989, 418178], [993327948212, 545209595854, 570920593694, 302569829821, 255059, 927188, 152140, 941631373433, 6, 342639316466], [315105357859, 287843, 460509, 210249404290, 1021859, 7, 13, 744763691879, 410506, 667996], [11, 10, 968337617545, 841891251527, 619612, 141565449453, 7, 2, 570258, 5], [271697, 542342, 313247, 1089077412428, 194678190967, 120641, 932795359865, 8, 2, 175620], [489008778450, 8, 14, 10, 592342247322, 95044296808, 527033447119, 5, 105653, 6], [639642, 454233586242, 934673, 393728917139, 727713, 8, 0, 6, 538909993424, 222888], [676486065077, 752605256346, 4, 728869, 4, 2, 945990572464, 1, 12, 100042924462], [388711, 8, 7597, 763659, 678499, 1, 456897, 383690, 10, 175931]] = 2131447971012669 := by decide +kernel

#print axioms cG0
#print axioms cG1
#print axioms cG2
#print axioms cG3
#print axioms cG4
#print axioms cG5
#print axioms cG6
#print axioms cG7
#print axioms cG8
#print axioms cG9
#print axioms cG10
#print axioms cG11
#print axioms cG12
#print axioms cG13
#print axioms cG14
#print axioms cG15
#print axioms cG16
#print axioms cG17
#print axioms cG18
#print axioms cG19
#print axioms cG20
#print axioms cG21
#print axioms cG22
#print axioms cG23
#print axioms cG24
#print axioms certG
#print axioms valG0
#print axioms valG1

end Uniform2752InteriorBandTransportCheckG
