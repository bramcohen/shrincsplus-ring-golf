import Uniform2754ChainWarmProofTraceStream64Q11S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "(?HM&;T>.l8+W<pAm<Vrq~]>cg&At1twmu&:[}w,6P~$]t${*^X&?G3|5]tiSzE~d+1n2[:[c'`6k<GiF{~/onN#F{GZD]6DNHEo~$ORfm|l##08D92DD~)b]Qf?C$-WL.@s~~~~~"
def low5 : List Nat := eval% b90List "kFW9`ut%e#i|4U~s?N>VU'=J:taMA~Y9I{ykzmCzdw2Q~>D@j7vB9Xy8#du~0tm{rf95Ug-1=I~%GVT]T=N#J?Pkd~gMN>D65sPa]2~&?EH5}.`6eh~,b|qN50Aw~4tAy%:}~~"
def wild6 : List Nat := eval% b90List "y1FwY-&QOX,G#T~{.kpTPWL_w&Q`#~Z.e}wdq*s5KH^G~>HZj_.)jMngpOU~0tz+(gnVwT2R8b~%GVityl7uKrWH)~gMcI&jRSZ9zO~&?Zv0'mR^V=~-AR%7Ke{:~$X@D3UL}~$=AFT`?~$;r`?"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
