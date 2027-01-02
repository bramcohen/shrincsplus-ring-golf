import Uniform2754ChainWarmProofTraceStream32Q18S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "%O`*>]3IAQdC^z8P%lF>D1Z6]'ED~Fa)gO)j7h@}_c)V04*|8=1'Vhdj~$$6f.t,/yj7c5/ZfCSY?IrG/6Tc~[[rDcN>Q`/Y%wdeZ&l.4Z1(f#~4w?Jv,+]Q^2'|Nq@L9'zP=`Z~&WOfA??OiP[-<0.)2J;JI8_~O{kq+[BiXGD0:XF#Q[cR9~'[6a(,hM]ME&kAT@r0#7~CWOSuA?g5z:QQ+sl-D~$teMeJfdS9M#9)2};~~~~~~~~~"
def low1 : List Nat := eval% b90List "1YnP(SA%ofSFF`~5-K%48RLlrMIY>~7;ob;4[BEi,x1E~4q49.4O*yY8:}t~/z0*skWc%ug2QW~/Xk{F@yodSNpit~-c]i3]31%4k/`3~){h-hHm6@0*zhh~&6K*7F$eTS`TX@~X9,%.DqMRc}E2~~~~~~~~~"
def wild2 : List Nat := eval% b90List ".6%ZZ?DkU8OCkt`/-Q^^~+O8(wa?qq}]1wQr`%41`~%{)ijdD.;9K'QA_<]'Ka~n9U4izsd(by{S[Tn9HX~1R?dO/|VZ$(+:bjInzS~$zP[ps,]XcW{8AH#WsO~3WSrlh>gj)Yb%ymo;$~$)kwfTu#kR?;8MPZX:~'0>WPV$r)HV>`KFdq~,Ey%[}r{O&xt}%d%~,,nXkBiCI:BVk?(~giG`:Eu,pDLt2~'Fu`5R+yR<g}~6{*GCWTqz8~i'6H-_Jl~$yq.cf$~&L1-F~&kj~&"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
