import Uniform2754ChainWarmProofTraceStream64Q18S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "b5qYyX`'|ksDKPr=)7+)41{7F8]~,Aa-'2n-g4v>1dKBnT<C(v3l7^f~:*AI?P^_G`JMzpxJRRxn&;@X#;~1Hf]Xcm-1;[XH{e>ZfO{d^3Rr~'[fZrs+}qg/D)dU169ZPydCN~xoNdtr|m[iY-JFnas+$=sT~/)qSr-Wed_@JSx9#8NdjT~$;7Fr5:,Vosc6F_0_/(D~,09,iQ'[B<@#kxq1Ie~S}{ks|$qPXE3M*NW~~~~~~~~~"
def low1 : List Nat := eval% b90List "*:;2L#<<|j^1CXo~*7n@LX3lBZEJu2^~*2P#_HHfe#.orZ4~(ei0rOAnJ.0C9i4~',>HBC8)cdZefcb~'%;1I'g?dPh7gjl~%r[We$b&jb)<IpZ~%&Xn+WMLKcxMQT^~y.HdD&Eh(zwW<P~0rpI|ItyogkZ2E~~~~~~~~~"
def wild2 : List Nat := eval% b90List "-Yb2&jPzKa=9B2f-^Qy3~(ky;o%$2%/H+,{U8yQzs~$(BuMtlHdsRtKx]NP,XD~6}roaptXSIkbG'`ayB`~&flrMfGm.w,A1)$5Jwr~P98];m;FF;uxMBgzha~'9AASXFYLRrSZ98x{p~;jsO>1+}^LKH,<S$3~$(Uug1W5%|kIQl8QV~%GB9n`hZm5XgcU10~%@_3Ter4RkETS=#~4@0GK,[ZJ26o5~$.2*t@vlXKS}~(,*qz*GV)S~4]1Y0vf/~Ouh+-I~sK_1~{<~%"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
