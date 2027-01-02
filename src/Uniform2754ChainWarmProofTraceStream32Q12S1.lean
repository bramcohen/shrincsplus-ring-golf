import Uniform2754ChainWarmProofTraceStream32Q12S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "$MEC+zE5X^UcU)atd<=(x<Ga0kSi~67Cr2)E&|7pV_EeO:'@0;[KZ8yC~K3{?x7Nk#/eWSIzNZVfD*XH+Qv~3{o3wVLOeGGQxG%Ba+P5.h2H[~&+wCIT3gt0{:^vTC21A9rC=x~CrF%9QwGQOyN``s/O9V04>~%H4wfIbOxw$HP*tw@51gr~/&;'Nypzg;ox14wLF&J~F|=Y9U5D>yu@eo#@&~oV0Vr$'M>yy[05+~~~"
def low1 : List Nat := eval% b90List "~~~~'E*VPM0cL5mIj~%_+L%.yKB}2sL~)`phM:Qq[izDi~/YqGJQvL?m4br~:cDyh@d8*=%0Q~&AN6Q4M'T_0J.~~~"
def wild2 : List Nat := eval% b90List "%9A/Q7JC.[4Y'yk*HtG~$Yb&cq)8H,Wgs8:oaHY~R$$WW>3`@eN3p|2TrE~0R/nD3WNKsKIo:}9K_~%Jx<d'@1;_ZPME8%pv~A6zVsS[cT}@VvQ`.S~%fgiMkHYE^AVPQpUn~3iFROw1l}|]LCw6E~`qM;?S1`/DLx/+P~$OT06E>=5eg;7mL~$EV_$mKu7e*i6H~%Z3)fm'0u_?q~%6gMuz>4@9"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
