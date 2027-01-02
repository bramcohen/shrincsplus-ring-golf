import Uniform2754ChainWarmProofTraceStream16Q16S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "$0@G(<ceIWwNjTt=.cpra3BH(Md~1GLO/C].9Ytzi%aj'W9ub80pc(~IKO|gL#rMfHk6ngGQ/X6eaB%8~;oVc?r>uO.+N'sxZ^F;'p&Z@~*XfNK$zUUb4W$#PKtJ=#gek~$Pt`i2?e*f+zkt]RygJfh{~68G)gMLF|kd+.hK6>>Sp~$l.I?y@[Fd{AHUWGBg+~/kk7z5u:a[fhR^/GP~]5OM9byg0z*+W%m~~~~~~~"
def low2 : List Nat := eval% b90List "+x#'OH`NrWRBe7~,X}d45]L,u?Yg=~,oj%yXydFU/?gB~+=*b<QTRU:@qX,~(NuK,[LDB)T|Dt~'qLjNr%V5Hs&3?~&Iim^lk]TPNV66~%w8*q9M=OqK__)~$0u('u$y.P2dyQ~1ISQ0i]GJe:@U~~~~~~~"
def wild3 : List Nat := eval% b90List "<'(aCM'<+{alzQ=2qJh~.p<yqaQZcqm`f6]%%$y~$']AzwPRJTiu_]TBtJ/~,G7r.<My}IZ7#9i*#y~$K_V9ha/$|awA=a}Hp~4s7)QKuqY]7>vd1S>~$WPa#_A0o`egnUD`R~,+,s,|Ak:y*9*ft@~FVu[wbH27hMY38H~r).wc(&0vm/Ie=~mrz<7pqSz'tnC~'UF8)':wsrM[~6wfcf%'S$^~^#FmN^Wo~$@Z6'bj~$`o=*~|6"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
