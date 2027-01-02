import Uniform2754ChainWarmProofTraceStream32Q18S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "$v$-rvA2$6<OH7UXnTi=JE~;]'DcId%EY0<ooln/]j|i~lm7=h@K|t^>?r`8N`CfV~V@3CH$ze4;w?q+.%g{%~5?cI##Bfy]zF/mOEeM~'-.E4Cp||.:8'p3Q1~]ek1PA[Pw7fh;}h~(FSJ`la%/(.WZJ~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "@t7{}JfBI^`kaQ~<|MLXd3CWbp6l{~;{)/.td)#|P9,_~7A*L)s?Y'[PDMR~0sbtYDiX4s[u'j~)=9>f.P[@ST?eo~$:%;J[.)Dx[M$P~^Wl^5z7FsG*u~(-3mT@o'Zi}~@QFOWAw:3~~~~~~~~~"
def wild6 : List Nat := eval% b90List "lh(tmbupK3)Qq#x~2epSGRD}$M-Hyr0~$#h9L/'fx:3tzWN~9-8?pkv3?eL{HF~1%Ve=,sjVGhp8v~)>ndXvKctPB.<m~$:2R(/y%Q]Fz4y~_J}sRdtx|g[U~+HN=U<`xh%R~*kF2.dQcMB~*8hNVxOSL~Y:a)1[z~&T4Wop~35_p~[J~&~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
