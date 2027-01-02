import Uniform2754ChainWarmProofTraceStream16Q11S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "$%pjnVj7K8z1xz)^#bokBa~./|z8*'oYL_covdv:HiFM~?k>H:iSeA0:;t8c40eS}~/P`*+7KT8xaN6e.`3fz~%Q,Y9}f8A$4F3sAox^~=GXB-t9:+I3Im_ii~$zil|e^?<^fR|2I~)G?Jx-wo}.a@_~~~~"
def low5 : List Nat := eval% b90List "txh36mbS6|KR{~pDY#<M+>9njV6~xRyo@a`5KDu:I~Q|WX0mw1j]=dt~Dr|mDFH*&w(Jj~1S&[@&RRw6.@(~%N=@|A[G0ui0h~^I=)fdA*uxW~$u/ui-.[6@~&Q,_iB`p~~"
def wild6 : List Nat := eval% b90List "'Pt2M=S+yOn)u5~$Y4NUpgEELEXvm~|M9<*7oA)YRLE~R0CETn=VqMbqh~Dsp7L{tGU}>z`~1S,mc>%0z,uZx~%N=oT8tBgQ8gJ~^L1LELo$*Pw~%%+u'Zwz,[~>w-$+qFT~9_]tGay~9E8Ik"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
