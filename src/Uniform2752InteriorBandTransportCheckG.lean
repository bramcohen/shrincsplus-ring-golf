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

def JG : List (List Nat) := (eval% matrix 130 40 2 "004{t0T2HJ{{jC1e*ixK9{>*k2LOuz4gmuIivSJ|0Ra90egHlI9smvi1^@z&078ubU$6jBj{u?p{sM*oG=Kn7y#P=H{ssR4xd2d+0YU+O0fzvf004>rk^=w$egV7yP{0770{;NMhyb7f0Ez&hfB+o508oqo@Yw-C0ssL0zX0&P08qdHpaOpYUWfot004*ppn?D#$^cLRzS;pm0)GH~zX0&P08qdHpaMStE{Fi2004#npo9P%$^cLRUfKab0zUvfzX0&P08qdHpaLHN7KsGQgaDw1036ByPyjC40YCyD03E*o@Vx*~&H$hQ0Ez&h0uKNR*Z}YX4*(6n0HBKiP@w_fsQ^%)1Hh{QP@M*ltpHG)2Y{~tP?`y_umDh+39$bFPyz=41(X7QmjF-z0Gk2euK-Y+0HB`(AfEtGiwjV#08onqz^njJ04|*X@UH++-2kA81yHO2Pyk+^0pP6wP~QNchX>HC08jwFp#spW08rropoI!hl>qRT1yG^`z^MRG;{c$84A8d#@R9)Tm;g|e20)|*0H^>^nE>#y0HCx0@RA0QrUme(08q97pt=T-0tWyDq5x310HB=`aGe04jR(-Z08p&}psfNhod7g}0zd!)uM!}Z0HCP=P_YUCiwr)E2*8yACW;fVffF925^$yfP_7eTl>tDK0HD7BP`DKEixRSg6_NnHixMEe08q>Ukgya0lL0`X0PwK@P{je@p#bo|0pPy?P}>2JzW`9T0YHlrQid3^0A7m}puYf6%K?zF6_AkuK%)Tgu>erR0pOzm@V^1zzW`9%0g%4|;I#ojixlFB8`1zSixx1y08q;Tkg*paj{%US0PwK@P{9G<r2z210pPy?P}>2JzX9O00YHlu!ipa902YfEz`p=c%K?y^7_g%Okf#7pzX3qM08p_2pqe1k01As0;J*M+%K-438BnnR@Qn{p$^cLR3cmoL%>eM55J0~G@T~w)jRD}T0HB)#z^?#MnFf%t08p0-0J8v4l@Cz008o?>Fr)xbqym1s08p9}u$u$GuK=K(6acLNpv?i0ixPm36i}TL5Um#=oe%J>7+{?b0IeASoeEH`8bF;0Ag&xB")
def FG : Fast := ⟨JG, LN⟩
def WG0 : List (List Nat) := (eval% matrix 64 32 1 "940+9K0G`C0XjW2J|jE;0V6y#J~}-B0X#f3J|=(w2&(`fg#ZwV06+yZeLOrrK!N}ufB*=y01yd6L^?etJtI6rMUwy!0Z2=N03d(>D1`tphX4=(Fn)#rAb<cUfdCM%03ZQOPJ;j-0ZmVX03ZQINrM1T0Y^%T03d(>2#Nq8fB*=M03d|`FqHrxvj7kQQdO4#Kmjd(h5#Ud04RX~5U&6r0ajRp03ZQZS%Ux|0Z>ze08jx@REhu~fB*=J03d(>2#o+Bg#a*>03fdb5dQ!W{{RpHTwj*~KmjU%h5#Ud04RX~5U&6r0bpW-03ZQjV}k%70a{&y08jy2UWx!9fB*=J03d(>2#o+Bg#a*>03fFT5dQ!W{{RsG01*EG5dQ!W{{RpHW@ncJKmjL#h5#Ud04RX~5QzXF")
theorem cG0 : chunkOk FG.joint true 512 WG0 = true := by decide +kernel
def WG1 : List (List Nat) := (eval% matrix 64 32 1 "4<;rjCp<i6W;!}1CL<$eW`h6_0bpQ*01yFSV1oc40cdE003ZQrX@dYD0c2!@03ZQnWs3kH0cdE803ZQmWQ_nIg#a*>03eqD5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RpHY;2YXK!5-NhX5b}Y;1u55QzXF")
theorem cG1 : chunkOk FG.joint true 576 WG1 = true := by decide +kernel
def WG2 : List (List Nat) := (eval% matrix 64 32 1 "4<;riCVP8qY&tq7CL<$kY=Zz00cdE001yFaXoCPC0c~xA03ZQxZ-W3J0cvW403ZQtYl{FN0d8)K03ZQsYK;IOg#a*>03gu-5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{Rp")
theorem cG2 : chunkOk FG.joint true 640 WG2 = true := by decide +kernel
def WG3 : List (List Nat) := (eval% matrix 64 32 1 "4<;riCVP8rZ8|z8CL<$mZuI~V{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01yFrd7S_t0dR1E05Aa?8;=061v)x9IwT~603ZV-Byn+p01yEsC4&GU10^MHZU")
theorem cG3 : chunkOk FG.joint true 704 WG3 = true := by decide +kernel
def WG4 : List (List Nat) := (eval% matrix 64 32 1 "2Rb@>dL$%paDxB{0daAG00;vmC2ehk00;?gZa6r4dLkllaDxB{0daAG00;vkBW-Pi00;?gZZ$P}dLbcjaEky40c~x802l*7L2Ye?03ekBC<ieydU_xraB%ei2n8-KdU_up^#BO}00;#uD|&h!9`OJO{{RU800{p82n8r8dU_ol=>Q1-00{p82>$>G{{RU800{p82>$>G")
theorem cG4 : chunkOk FG.joint true 768 WG4 = true := by decide +kernel
def WG5 : List (List Nat) := (eval% matrix 64 32 1 "2PP(ZdK?^ZaDe~_0~;G~aP<HX{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01yEh8lwOp0T>vK03d|`7=-``g#bv003Z")
theorem cG5 : chunkOk FG.joint true 832 WG5 = true := by decide +kernel
def WG6 : List (List Nat) := (eval% matrix 64 32 1 "2PP(ZdKegRaESm20UH~O00;#b7;<taCxZY8g8(3b01$%!2#Ww9g#Zwh03eqD5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RpH6&0ZXAb|h~lK?;g78Z*DAORT}hX6n")
theorem cG6 : chunkOk FG.joint true 896 WG6 = true := by decide +kernel
def WG7 : List (List Nat) := (eval% matrix 64 32 1 "2`DIfdJ_|Jaw#c;00@Bq5CIn#fdCML00@HsAOmxADk_5j2!jA1fdCML00@f!AcX)Bl>i{801*EG5dQ!W{{RsG01*EG5dQ!W0T2+O03d+?2$KLn0TB_403ZPr6o&)Q2`ejldJYbAb1W=@00@Hs5CIYrfdCMJ00@NuAOm!CEiHop2!jA1fdCML00@f!AcX)Bl>i{G01*EG5dQ!W0SgPE03d+?2$KLn0SpX_03ZPm4~GHJ2`(;rdI<@1bT2P~00@Hs5CIJhfdCMJ00@NuAOm%EFffAv2!jA1fdCML00@f!AcX)Bl>i{K01yEN2B82TfdB}T06+l;2a5n80SXF-0MH3BF?xCg1a);XGJyaHg8&c#2nc}y5P<*)g#aJ}c6Ku}g8&GF03d+?5Q6{+ivS>n01$@&AO$oudU^!~g#bX001yc`H+p&k0(N#bHh};LkpK_{aBu<wcXxpRD3JgN2RS)-cmo4`e1iZ8fdCKzdU}Zf2nRbmcz6H+dU}Td2nBk2004M+g#ZW")
theorem cG7 : chunkOk FG.joint true 960 WG7 = true := by decide +kernel
def WG8 : List (List Nat) := (eval% matrix 64 32 1 "2Rl1>cmM!;dWQfA1$ue_0C;$X00;pzG=l&jhX4qJ02qe=2myC@fdC+h00@HsAOU=QfdC){Gc$L0KR<y0AcFu1ivSP>aBwp-c6NgR5Q6{+kpK`0LPC0aCMI@vLqn4Q5CKR?fdC+Z02qY;FoysT0WdIy03d+?2!Q|)jQ}74b#;RPK!E@Vg8&c#LPCQ85QP9B0ZdGT03ZQPO@ja+0Y*lH03ZQJM~MI+fdD9p03d+?D2)Ihg#a*>03fpf5CKwBmjFNkEiHurAb|h~fdCMV03ZQ$bb|mufdB}D01yF8OoIRrg#aJ{R#t-mAOTlbg8(1_P*8&aAOTTPi2xvh04Rw7Ab|iVjQ}8p05FvRAg=%r{{RsG01yFOT$cer0V*nm03d+?2!Q|)jQ}74b8~|LK!E@Vg8&c#R#t-m5QP9B0bpQ*03ZQjVS@l50a{vv03ZQdTZsT5fdD9p03d+?D2)Ihg#a*>03fFT5dQ!W{{RsG01*EG5dQ!W{{RpHW@eWIKmjKwg#aLd00@Bq5Q_jH")
theorem cG8 : chunkOk FG.joint true 1024 WG8 = true := by decide +kernel
def WG9 : List (List Nat) := (eval% matrix 64 32 1 "2`49Va%N_FdL|}=00@Bq5CLFdfdCMJ00@Hs5CLdtg8(1_X=#H15CLRlg8(1_Wo3x~Ab|iVi2xvh04R+BAcX)hl>i`@01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W0c>oM2S9}fxPbs5i2w+T03Z")
theorem cG9 : chunkOk FG.joint true 1088 WG9 = true := by decide +kernel
def WG10 : List (List Nat) := (eval% matrix 64 32 1 "2PP(PaBOUPdWirC0cdE800;qXZG!*^0dH@E02l#kYJ&g>0c&fE03ZQwZiN6Kg#ajx03d|`FqHrx(*O|v01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5C")
theorem cG10 : chunkOk FG.joint true 1152 WG10 = true := by decide +kernel
def WG11 : List (List Nat) := (eval% matrix 64 32 1 "2PP(PaBXdRdVv5418#15dh-Af{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01yFfZJhuh0dR1G00@x)umd_eZf=DDAOUf4fdCKzadC+NU;")
theorem cG11 : chunkOk FG.joint true 1216 WG11 = true := by decide +kernel
def WG12 : List (List Nat) := (eval% matrix 64 32 1 "4SITRZg6mVdU|?oZE<md00;wdacymZ00;$eaBgmTdV>HU0VXDc03ZQ6I)eZp0VXDc03ZQ6I*9-vfdD9h01$-$Ab|h~ivS>t01%G=AkzR4{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01y")
theorem cG12 : chunkOk FG.joint true 1280 WG12 = true := by decide +kernel
def WG13 : List (List Nat) := (eval% matrix 64 32 1 "3wnBPZg6lWCVF~pZGiv?^8gV401*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5CLjxod6((04S3HKmluOivS=2Z*PeJKm")
theorem cG13 : chunkOk FG.joint true 1344 WG13 = true := by decide +kernel
def WG14 : List (List Nat) := (eval% matrix 64 32 1 "2YPyFXmD^QCWinB0c>oG00;wUXmWCe00@HsAcp`5jQ}74Cnt#jD1iVFi2xv%01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W0c2#M03d+?D3bs{0cB;203ZQrX^8+p")
theorem cG14 : chunkOk FG.joint true 1408 WG14 = true := by decide +kernel
def WG15 : List (List Nat) := (eval% matrix 64 32 1 "2YPy7U~+OMCW8P71t%wZdS+&U01$xy2!j9+1z=!vb0#K(00@HsAb|i7g8&GP03ZP>DuDnHg#aLd01$})Ag2Hj{{RsG01*EG5dQ!W{{RsG01yFMTA=_SfdD9z06+m-TZ;f70byZ_06+m&R)GLOfdB}D05AbuT!8>EfdB}F03ZW&bS5T)00@HsAb|i7g8&GP03ZP^Er9?Kg#aLd01$})Ag=%r{{RsG01yFCP@w=IfdD9z06+mzQHuZ|0asUx06+muOo0GEfdB}D05AbkQh@+4fdB}F03ZW(btWc*00@HsAb|i7g8&GP03ZP{Fo6INg#aLd01$})AhQ4v0Y*ll03d+?D3bs{0Y^uR03ZQPO^X0P0YXB706>8N2!jAH0Z2%J05E|72!#M319o;MCW8P7g8(3b01$%!2#o+B0W&j!01$-$AcFu90YgKD03ee95CuO!c6Ky0fdB}R01yRma6dnHcYy#PfdB}B05FRH5C?d8004Y^G&F$#2!j9^i2w+L02l#!dW8T8g8(1_czA~Z2m")
theorem cG15 : chunkOk FG.joint true 1472 WG15 = true := by decide +kernel
def WG16 : List (List Nat) := (eval% matrix 64 32 1 "2Y7e@0D5{mJB0uU1$ue_0C;$Z00^A`AP0AM0|R<`IXQ^{2nBd}IXQfMg8&EzcXt8;dU`iEkpKt<aBw#_c6NaP5CJweg8&GT01yoX1bTWiGj?_b1$ufkG>-rf0SE|z03d?^C;>4sfdB}J01$-$Ab|iVkpLh8b#;LN7y&XefdB}D01yEL1cLw&g#aKC2?=_7Ffes>3JQ99E-rO-1_pxw5CI1VfdCMN03d+?2#Ek7fdB}N03d|`FqHrxvj7kQ4Gp0HAb|iVkpQp(baa6L7y&OYfdB}D01yEQ34;I-g#aKC4i0*HEiH6(4-a~JD=Tz#3k!n)5CIGffdCMN03d+?2#Ek7fdB}N03d|`FqHrxuK*DL01*EG5CIYrp#UI(04R|GumN*(fdCi*EG&Tl2!j9+0S*p>01$-$AQ2N2dU`4<b8{3FdU_}*b8`?7g8&c#5fOm^5QP9BfdB}J03d+?2#o+Bg#a*>03fFT5dQ!W{{RsG01*EG5dQ!W{{RpH7Z;%bAb|iVkpr*")
theorem cG16 : chunkOk FG.joint true 1536 WG16 = true := by decide +kernel
def WG17 : List (List Nat) := (eval% matrix 64 32 1 "2Xb;37kYXrDT4qA1t=(TauXAQ01$xy2!j9+5f~VHdM77xav2$VdL|}vaupSW01yEd7J&c|g#aLd00@ZyAb|h~jQ}8p05FvRAeR6T{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01yEi8=(LofdD9x2e1")
theorem cG17 : chunkOk FG.joint true 1600 WG17 = true := by decide +kernel
def WG18 : List (List Nat) := (eval% matrix 64 32 1 "2XJs38+v*sCWinB0T>vG00^f5AORd4ivS=28XAoNAcX)(l>i{s01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W")
theorem cG18 : chunkOk FG.joint true 1664 WG18 = true := by decide +kernel
def WG19 : List (List Nat) := (eval% matrix 64 32 1 "3vh578+v*sCU9^Z9Dx7`j{pz_9UXdlC@ARw2>$>G{{RU800{p82>$>G{{RU800;#h9(sB!EAapb{{RU800{p82n8P>dU`G{^#BO}00;#jAbNT+G4%il32kj5A$oc>HE?i~00;wZZ9zeS00@-;C<$(EBO`ixI5=%>g8&Evad9FdfdB{raBzbF2m")
theorem cG19 : chunkOk FG.joint true 1728 WG19 = true := by decide +kernel
def WG20 : List (List Nat) := (eval% matrix 64 32 1 "32tsBC3<=~I&E!(00;wdaU>*x00;qaaDxB{fdC)@CMJUbAOSi$g8(1_CMJUbAb|i718#03BZB}S3441cCMG6sZW|ke03ZQ*d4T{Bi2xvr01%G=Ak_d6{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01y")
theorem cG20 : chunkOk FG.joint true 1792 WG20 = true := by decide +kernel
def WG21 : List (List Nat) := (eval% matrix 64 32 1 "3~p{CBPJ#~I&E!xdnSMY0r3D3{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01yFcYNG%k0cvWK06+n2Yl{FN0dH@M06+")
theorem cG21 : chunkOk FG.joint true 1856 WG21 = true := by decide +kernel
def WG22 : List (List Nat) := (eval% matrix 64 32 1 "5ol;5BPJ#~I%sHndnP6(CTwhj01yFeY=Zz0hX5b}JUoj4AOSo)jQ}74Cntdb5QP9BfdCMR03eqD5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RsG01*EG5dQ!W{{RpHWMrcNAOU1#lK?;gWo3&1AOUG<ivU0")
theorem cG22 : chunkOk FG.joint true 1920 WG22 = true := by decide +kernel
def WG23 : List (List Nat) := (eval% matrix 64 32 1 "5nx~=BPJ#~I$&TtJSQh6CT3=X01yFYW`h6_5n^CGBRwWPI$~fvJb@=YCTC`Y01yFZW`Y0^iU1%1fGU9i5QP9BfdCMR03fFT5dQ!W{{RsG01*EG5dQ!W{{RpHU0S06AOT%klK?;gUR#R*AOT}xivU0YSXP4oKmk}*g8(oAUtEI#AOT-ouK*wce=UIkP=x>>fdCMR03fdb5dQ!W{{RpHQ&6J-AOTZQlK?;gR8flnAOTrdivU0YPE3OUKmkrng8(oARZ@chAOTfUuK*wcelURmP=x>>fdCMR03fpf5CKU>qW~ZQNk)?ZKmkfeivS=2Pfd#eKmkNTg8)DQL_&iAFab+Qg8(1_OGvK(AOU?dfdEj203d?^5CKI)g#aLv01yd4KRhEoG(9>%KeGT34FLc>CO$MgJOKbaJU%pm01$%!AcFu9i2xu4Jvu%#JR^+&AO")
theorem cG23 : chunkOk FG.joint true 1984 WG23 = true := by decide +kernel
def WG24 : List (List Nat) := (eval% matrix 1 32 1 "9{~V8CO$MgJOKbbIzBW!BLM(BBR(`eIspJYJU%o%CI")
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
