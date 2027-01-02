import Uniform2752InteriorBandSieveMinimalSparse

/-! The exact `minimal()` counts with last age `z1 = 1`, packed via
ImageStreamCodec2752 + `eval%`, and the check that they pack to the dense root numbers. -/

namespace Uniform2752InteriorBandSieveMinimalTable1
open Uniform2752InteriorBandSieveMinimal Uniform2752InteriorBandSieveMinimalSparse
set_option maxRecDepth 200000
set_option maxHeartbeats 800000000

private def mStream0 : String := "a?k*i2muxd0u%@W5(ojA2LhJ|0+j~>lLrEk2LT)h0vZPb7zY9t2Lcoa0ul!T5C;OE1_GT10-FW`nFa!v1_G4^0+R*;kp=>f1_2@l0w4wg9tHv&1_Bxe0vHAY76t+o1_BZW0uTlQ4h8|G1p=c5e*&Qe0-pr}odp7$1p=7`0+$5>l?4Km1p<);0*?g(jRgTH1p+1o0we_jA_W2<1p*!g0vrVb8U+Fv1p*cY0u%)T5(NSf1p*EQ0t^KKs{{h61Olf70;L23qXYt>1OlG~0-Xc`n*;)x1Ok@?0+j>;lLP{h1Okr)0*wR$i+=<GE(8KB1Oh4q0w@FmCIkW`1Og%i0w4qe9s~j$1Ogfa0vH4W76bwm1OgHS0uTfO4g>-W1OW;J0kH!DuLA<D0|Ki90;vN6rvn0|0|KK10-*x}p92D&0|J`^0+|B>mjeQo0|Ju+0+9m(j{^dY0|AQz0f_?vGy?)M0|I|A0|G7s0xSapDgy#20|F)k0we<hA_D>-0|Fic0vrPZ8Uq3t0|FKU0u%!R5(5Dc0|5>L0Sp5H3IhQM0|B=J0<{7HvjPIK0s^lB0<8i9s{#V40s^N30;K{1qXGe;0s@}`0i6N?n*sru0s)r-0hIy)lL7&e0s)T#0gVEG0gD0wi2?yS0s%Mz0yY8yGy(!L0s$}r0xkjpECK>50s$xj0VDzeA_4&*0s$TZ0UQDW8Ug_r0s#~P0TKcM5CQ=V0s*}N0lNVKxd8#U0RgiC0kHuAuK@w80Rf`{0igi_p8)}z0RfW%0YCu(J^=wb0Rb`r0U`kb!2kgOh5!K~Kmdyc0S*NL3<UuS1p$!+0gnU$jRXOU1ObTz0TcuQ5(EK)0et`gg8_XA2m}F_0|Au-0fhls00D*pSq_H-0U84V7y|(o0|68R0gnMS0R{t~0TBR&ngH+t1Okcx*Z_lp0MCK|%ngeGj|Tw~2LTWV0S*TNhyxD;0*wX%jspV&0t^NLlmhnv0)PPyngZ(p0)PP~o&w*40Y0Gu(}n?7n*zs@0d4{+0|A%<yO;rn1+4-Bs{#Rn0<Qo8g#xbt0fz#wmjRmsFaiOB0-yi^i~^tl9E|~|hysg(0)hZCg8`=mx&V;~0fGeP0|F2T0f+?V00MvkzmEjwfC0;i1m=tZ*NFt?k^$q11m>6l?}-HFo&o!;1m*w&fC2}v1m*w&g8~z<1m=kX9|AH10h|QppaZc5wE_XN0s)2u=7It@00D;rH<AS7ivlzVI06AS0s%Av0f7YIi2^-|1LT1MH-`ks0IPxoxd1wY0yGfQ01^oSl?Vcp2mz4@0T>7ZfCnjt0z(3u2LgZxFN^|70v-nffCn{_0#5;<27w1Vm;zM-BnAS22SJ_!TLPyA0)Picqyk|ADg^?72TiI1X9BGR0*nV!qy%&VFa!dO2U)5Fh61w#0*nV=umqR@HlGJ&00E=|e+9V$0k;AHhzDx`0e}L9hXlNW1i6g|Xod%6f(B6lJb(vfh606%1i}C)h6ZVZ0)hY#g9lB50)haqf(JVQK7#^(0MLd4e*glb0)GGk=>mWM0)PJke*giF0)GGkngV|S0fGen00Eo=e}Mvgi3#Tb0e}Sof(JMN0)qts0Hcore259*0E>$Pc>pqn0(k%`hzZgF8iEPQ1HS<Qy@CnD0I`Azv;aVZ2+#"
private def vStream0 : String := "emC6#5dmq@2VDq21@!^jA{AX9dm4HV$p|e32mwne{z~&q!8ijZyBRtSmIUeBJxPEEmQ{f4U++psH252f3%vu#Zb_S_T-0yKhoNeR&2H;TM=3WGSqRJmjax?QsRHDh<>tZJsNj~{b?QtJE9Vvo3=9Ro0ch4X(~1DTf4axGtBROnkF0u8Sq?aQAW;;$3)}_I0we)SydvmZ?0ZaxSaMKhY-2uINk;E3vK+h;APq1G@C5k+k^!n5v=Njs={{;k7CGE8axxe%rY4^nqY$(Tj|c_^s{|$kH3Cclqb?B}2h<fV7%3e<6xI@@5%v-}4lWCx1!n{$1ApNHWdb1rkOBX!O(_)!DFV+2mIkT`Zv>bH+ymzYCj+Ge&O`y9@3`-#hBP=A7YPV=Hv%02b^>oB0fAHjQ_m_9F(XPHHVy?11rT=@X&VYN6$Jzl2?GHT2m}HF4KpqpT%Ltc9%c3o0pNjF7)k0U0UQCzhH*3-BACV8l5l@lSSTzA2}D|8Par5P9~2e?0TLn*AP5K$2mt~K1p@&ABGsNydIEj}!2(nPf~o{a3AG6*2M+`$0*x~UfDe2V$PteWt_TVR4gzu<20RkZ8R#086?_nb45A0s15g21jRf=$S{Q^I`xopI>klRjx(7G}#{uFbjsmC(0uda46gU!)4r>g;3iSsp1-Jr!0o^zt4FP-w><GvTunE8iN(K-HsRXP8=m97Jxo|Kr6ig%nmID+7;RAjGSpo<G-T_<z{Y+XgC@3T#2o0Dh0q{csR-j^yG+Gh}4ipp+5CQ=jOc+QL3LOms1PTTM0u2WP0s%Lf0UiNqu?3a~fBFOh0<rN7au|UYCJsXfXam~_749)pIlL`$9h?#^3cdrr))|aQ&0sKE6GI{}av~lS+z847p0F5*Ppoz1d7WdrOw>KPEnypC4N?Ub0&$QM@I%gP(04y*%2Gi`syi_&=owKBmIiPGN&#l}3ivHvOlVm1Pp&^DID9ivDSw<Cix46Sv;~?2<N*o+HUI_07*Z<4F@7xoB)uLaA21p)6g3Pw2aW`?1EK=r0Wbk#AF~0B3Um@U6@C+l4j&Bm4803j3GoF+12qEf0mlJ|0WJZ?LMjnwaszD!bOxRVoCCB2ZUguOjsijgmcf9zu$y{678nu+56;p7HUWRm0c6aK1OZN)9S|)pHyR@d1_=WJ9%mX=6bvpB1qKfX0|E~R1OfpfApy8hm;|B)>I0Yor0xsy6sr@g3<d{M1MMvqSTPGZ#xBht5*2$3U<B|>AG}iSZeD6bQ(QluEwmcb3j_q#pCaaHahy`8LXZG=v|-ps11mrkF$p+-1FnW1B4}Z!e!=6h?3vStGI4ED5;1}r(hWTZG6H;y6^v4gi~Ok_qkNBygno8^U!p<CC%6|@4w?sZ17rbK84SEM0$gl!hH+$L++0#v3rpfSvLrqiZ4ZtLIR=yi&jHdlP6a9(J}~|~EIi~h_%5t3k12{F6BdRJx(SX4e~|^w1C#=M0q9;BzyT@?DipdHkr<W}z7gaR)ew9QHwkhD9|RNw%mPpX%>hyYy_7;63}}o4%mz9K4hWtELj_O-90ghf3IpCa0kq}N#i(O8H5v{I1rN~R0a5`W0(=<(q$UAky($(kE;}MG4hRYb0Ul@^VjB)G6$J(l34j4#fdi@51qS~G2LA;H"

open scoped FastLit in
private def allTabs : List (List (Nat × Nat)) := eval%
  unpackMinimalAll (Alias29.Streams.decode mStream0 (List.replicate 3090 1)).toArray (Alias29.Streams.decode vStream0 (List.replicate 1635 1)).toArray

def tab (a1 e : Nat) : List (Nat × Nat) :=
  if a1 < 7 ∧ e < 3 then allTabs.getD (3 * a1 + e) [] else []

theorem tab_ok : ∀ a1 < 7, ∀ e < 3, WF 100000 (tab a1 e) = true ∧ pick e (rootTri 1 a1) = encT (tab a1 e) := by
  decide +kernel

end Uniform2752InteriorBandSieveMinimalTable1
