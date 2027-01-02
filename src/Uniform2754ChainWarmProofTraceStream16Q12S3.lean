import Uniform2754ChainWarmProofTraceStream16Q12S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "%`l=146PboE7r6=[Da&d0Tn'j~A$6S*m@[b)i|7xaRHA@usk=E~syk:cYgJMntqm=`C%zzg.r'~K+<A2Y'bZV,MJ*'&D;s+?[~,Q}2*<'.nEG`Qlv5;yz>s~$AfrwDoYgAa=E2#>2DWL~.+L@S;#ktX+vf0&9/Y~bLSn)_0HQlY&b6@D~%bM$C1X{D#FERjp~(pw4627XsxmBv~~~"
def low3 : List Nat := eval% b90List "_$qde2;abvS}G~dj$]tlZ;$xp/r~uLLt&@{f'7rxR~v92-N<wn@L.C/~$);zKRsSEN]AgX~]xL:$RKID323>~Iz/43/#)UL4>b~5Nj&lh2t37isO~&?4(XHqqn]@lo~C.lYYO}pTyQ~~~"
def wild4 : List Nat := eval% b90List ")ic^xjQ@Wa(M4{=]b~$eD/}$5_xr0mV>{$_~+tp(::KB$[D6@*z[~MqMeSC5vAanj)|a~(mh;8TdU.'0O}=G~hib*,H$U5y>qW4~)kAZ}pzY{:seLa~ZJ3&APzt/>XS(~'s`MtTVOfGf6h~&qsb(O]?@RD_~&;v9zK6Xj*g~)HwG|&35A~([S7&d?"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
