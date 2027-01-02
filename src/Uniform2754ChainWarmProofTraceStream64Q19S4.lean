import Uniform2754ChainWarmProofTraceStream64Q19S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List ")-kaiIbsTV[]gQeo,?X1>On~tGkDITk;*rE(#$o/Qmx+Ev~%a>i&z/:$(Li+3eJSx,aa`~$|*,;%,K(;f|1/GbLUx5r~g*gi3h4EM[(37PoFgx>~2}IIJ?q-fJ_p[<p-k4~%`.^2]HH1TCuj67@1~?Att_..#4$9/&At~~~~~~~~~~~~"
def low4 : List Nat := eval% b90List "63j?>t4Y'+r%.l@~8lTO0kr:'j]6_Ll~5(0p9,^:I_Rf04c~.IuXHGQvqel'>|t~+{j])WEl(oX_9HY~('1d[BMKrFu5d-1~$WPS*9_q4b<uJ?k~&([AuQc^t{4}Zy~=/i)k[mNT6'U~$nOJ.Mr{S=]~~~~~~~~~~"
def wild5 : List Nat := eval% b90List "%TqCz#Z}JmJzUu?'?~Wmh,uy1WHK=,%^@(~%t.Imp:AF$>BG0hl~6j{T5fAM>9a)3@w~,m2;k&Rqh%&IVWg~(0dw>^;h3CWVRpn~$XFu|.1HqX+C#=Y~&-o'v<#)[es-;1~Q6W7jFmwu<E;~R<I6+&aP|jP~OC+d:7mFDn~'.z?AGOdm~>^Bu=s'~$[eaf|~)j7O~8_~%~%~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
