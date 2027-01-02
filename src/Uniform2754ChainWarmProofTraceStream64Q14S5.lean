import Uniform2754ChainWarmProofTraceStream64Q14S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "5tsJNGA06Nv.(+:<]@j.K~%AHX8W_,9%{w7jSrIXtwd~)AX$9.W#KB+)9*Il]AwZ~&MfH7iqN55ynZDuq8B>~w*wia,._7yGsJ7izs~1;duj`nW[+Q1uR{]~$BO.Xa(3L**9cyD~~~~~~~~"
def low5 : List Nat := eval% b90List "%,NY}SgR]Wgx];5~%)XRHzL+Clos&,]~$3dj{.:QX/7W^_7~xNP2c_qqXkI6}:~Wllp[/q}_c7y|M~+Yh(3{rJ#<=knB~.g}yV+o:B:jaM~nOuJMb||a=8~'*tTPJJIRm~2B.ZS`+(~~~~~"
def wild6 : List Nat := eval% b90List "%uK5x+}W9s0YOLi~%H$4ADe6x8<6%Cf~$6loG%:uzWJ1<&z~x^k:h_$<Y3K^9c~WmBUGH@m>P'KP(~+YiG|P^gKiMi=j~.h($*bt^HgRAv~niy%aA1q0K(~(0WV>^d6yp~%Ouk?Kx`U~%4?)<b3v~+6'3{w~8cN8~CT~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
