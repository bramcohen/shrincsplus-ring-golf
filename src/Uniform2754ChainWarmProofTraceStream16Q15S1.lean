import Uniform2754ChainWarmProofTraceStream16Q15S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List ")TOIA]O{T#`Ji^'X0b_CM.,-bMqz~$,a^o*U$[[%l+^c<f-:+4kaJ[NJp~%jj_Dy/E&Eu4;%:nL2,GM`VrTaZ~$H0|QjR(kN2XfWj?b>*bc`iN,4~B?)Z5yNAL7jyzG;.%:-LSdx)~'dd>PNg@i,'EB.E]9,<D>6H~NL,td+L1fnu}hcQlKJSRI~&3{t9Z_,cnCynW%Hf%d7~2SwUkSH$pD_WDi|CGX~Yq0QW_ga>-0Dp;6f~~~~~~"
def low1 : List Nat := eval% b90List "3;J$F:|?f89QL~45NZOb$.R.Ynl~?,YX(a@Yalv<@~P@mBA_$k49<l]~;w^mVw;I&Q$xT~]KoBiVvY|KZgU~J,S7)097>yQ&=~m8H>Kx|q-kfRX~J.Ack6S(bqV#X~.A|pJ/V(zH9/L~~~~~~"
def wild2 : List Nat := eval% b90List "%+akdH&+Qg[2F]e-*wgO~$wL6c+|,(;y&+lN,jkx)~o^wO1r/R.84E9ZOZZdh~99m$W#'xcgvCyQZNH{-~'E^^;#pTyE'c4-GIxE|~X=<i,yYc8>ny2jS2(5~(#J_:[0m(_8Eq.SlqS~@4fJg1p3?uMI6XW]$~$9J&iFxsUf>/8{$FT~%m@_POkNM8L[M4A'~%a_Mv|nZ*$Te(aC~/cH<fCCn8&S,,~N+[:K@l_{IN~$,;IM{SC_9~$T6BKAS=~}jmdw"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
