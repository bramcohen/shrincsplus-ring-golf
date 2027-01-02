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
def kept1 : List Nat := eval% b90List "$*PN()8|()wJh}NNQg/>lwFH:F?s~0[6<SOio`#W8H?LJmz=_[xK3Pux~@[jdBe>S{O9[zs`UH9]]rO+G&9~/6ZM&ip0J}`SMUtzd-Kqrc?S8~%Fk@m#kn{rz@96BcgGGu-^5o~<5DaT4'c6nTX|9|OU31rL-~$w6y*_#}9-5<Y;m*2|Ruk~,%@qgf$GxmZ-Lq[P1j>~@9sT=_Gg@CiTW&&*2~chz:z6)8O>aQCT}~~~"
def low1 : List Nat := eval% b90List "~~~~&n*fPEl3NuN9+~%?k)s+@.-]>8R~(o2@&]{PNc+CV~-0GIA:aUwZZS7~6pc_s3NK#mw8*~%v3fA'E?Ys;{I~~~"
def wild2 : List Nat := eval% b90List "$no}eT-ph<9RP#/2;F2~$?#1'sC##:a2R#:zdHm~I'^3<n(arAZE8$/CqF~-Bg%3QZHH;'+#l3M@*~%$I$d]`,j>?4thWSw|~;Ii,?}aY{/t<B<ENU~%=/FS8}S#|4rF;G3C~0A2<4`^Eay|;G8^B~V45pRQ'?v.,f00+~$;Zza)gi[f90:aX~$44%TCO<ch;P|)~%>[:Z+eJ4ioy~$}w-&#SBNi"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
