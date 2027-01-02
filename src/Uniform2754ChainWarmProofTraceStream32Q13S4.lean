import Uniform2754ChainWarmProofTraceStream32Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "(Z?6'#SVzLTSz';3YZ,Z,Cm~d'yBHSq1mv.bWYaa*PU(^:~$vLsX4Yd5o1t/)QF@{{Th6~|Q3ixuancd)V%e'XUW]'~8fW4R|//eeIUWGY*m(D~&5cDE:u'Dgb+|R(Nj+~?7b.-QziUT2t/jIc~$v<DK1*bJ,*K8I*~(r((-f=]7u,t5~~~~~"
def low4 : List Nat := eval% b90List "'hY{UVB9?W.dZ&~'8}Aa{Kt{T,V|/~&8h0.+-Z;,ApUJ~%g:()slFNqRZtN~$jLFe8A=0s5e%C~$,ZlM8PR@P)EX#~R>0WQy=<ia}+S~(.+Q:0w%52SXo~b41UAInpd0j~%*X2s2Xcj_~~~~"
def wild5 : List Nat := eval% b90List "$UNKu}:iCc,sf|{W~@5nWuZ,Bla]57q2~$GQ|)<@%S/m/%h#~)u1+L]1K4B/+g#~%9]ag,dwB4YeqA~$2(V`khF/w<gqX~Rlt5cn:O}y(wA~(1'V%fHKK@ojF~mRgm%o6Uncd~>MC8`g(Zs,~:sDx5Vzg;~iD+|-4:~$A7sMw~$'8w"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
