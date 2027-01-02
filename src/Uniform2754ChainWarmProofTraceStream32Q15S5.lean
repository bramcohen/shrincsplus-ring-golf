import Uniform2754ChainWarmProofTraceStream32Q15S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "$(itZ#M77:nzns}3NeLClq~0`#dT`O?H^4lkQuAOB@v:~G*c.p2.JDy32_)[@*Xx6~8W'&REv&Gj,)5*;()|5~(wWEqcA5H8_+j2<ne,~$'FnmM+Jc%6yLSo;l~/6OuD[%Hkbrnh?Q~oqs76dn:6F,Vl~~~~~~~~"
def low5 : List Nat := eval% b90List ",Z#z?JzT<DET,u~.Y$oyF_OLRQkv3~*k}c?$lp/kG:aS~'fVPnr(c#2b?Cf~&P:Y+ih?Gfa`F+~$z/MPD+p[c^(]:~1x.3)DkVrGfmu~*O$uKv;%>p2*~N7*Z0agsQf~$w77B>:@7~~~~~~"
def wild6 : List Nat := eval% b90List "'7?RvQU.XM/xoW1~yX=b|6lzK;zG6j~/7AEYdBnkr_/Ll~'n}VW19A4ZK>Mw~&PwtXzG^:65dRv~$z6[E7mW_Z<.=<~1xinJOl8tf3;g~*RlnhI]Tvs$j~]X}kWC>&yr~EsaTBC0/%~B,S>p9}8~$WF7a+D~(<:8R~/{(~6~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
