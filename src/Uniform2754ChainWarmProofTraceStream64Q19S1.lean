import Uniform2754ChainWarmProofTraceStream64Q19S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "iI,R@2.k8+iRTBC)8eRJj@_NN;%~-[-1/.`3%I0bVx@_&E^O:-$DnC0~=t6q[i*X7EfX9wr(hOS-}w&F_J~4cHsGSI:03Ne{FUZMP?9Ki5jq~)&Ks*,pI?+D7Ti9zzZq{.o[b~$?4P(_Iy<('U:9p`6yd/_Y9~5*-`2Pc6YpPwI&WW:2Z'Z~%'x2gfCvF.Xm=_)^BG@C~3.W9-.vQ|IHnFR[jG?~$'Kr=0E=ppG/e8b)X~~~~~~~~~~"
def low1 : List Nat := eval% b90List "0LT<xz<vQT4X/J8~1z#7`>j]DJA=}OW~/6.T.XUh.P|pdFJ~-8q{KXew?Y`Ud(]~-`W8Y+;A&v/0Jay~)>D<R:S[WC1q_lQ~'+I9mK-X,OWD7Jo~%zH]TZ<SFxW8B|w~$C3^U9faXL.1e,8~Cfbj[KY)PHbZQ]~~~~~~~~~~"
def wild2 : List Nat := eval% b90List "92UVL4}OQD9bp8reiGYv~/2QVs7&^c^.dCi2C1dZ$~%9V-q)[oV2`yfaA7ju0j~MbuS7S'kdjqU_5hy_+W~*}Px[^8YqSqxO:w/7qG~$)aSU4Y^HD#2$hdSm44~,*5Kzo3D+){/T;@f?i~X#$f?/ZQ0fXn:S%D&~%;MUJN^L?z:Z8Qp:o~(0fy5Wb6cyGMf>l5~(%#u@;e>slh$<SO~LmPfQ8R'&?qiJ~&*oX>v'UckdN~3;jwxuEK{z~g:$IJ2,<~%D=DYmS~(VEEN~,0<~.~%"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
