import Uniform2754ChainWarmProofTraceStream16Q19S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "$ByHBVf#,)|YF;FAHO7W$xM8S?J~4B?a0po<4n*C7/fX`cZZ,sNL,$~Vpzcf(e?rZVt%L',lEIal/feC~J>k{}I{ASDtNC0WST/lmCWcF~2?^/H?Wzcb5QN{'72R?(.q|~&k1`,AvQ@?c]my%WPvyw%K~_6G@DTw>&acBpxtdh[/u~*Z}1yA$2:c02WLa:AZc~gYhvcB<%iYV(1#&R@~'v#Hu#97/fM2moGk~~~~~~~~~~"
def low2 : List Nat := eval% b90List "Y|:$v0Rw(/[,.{~^/=n*$K77u^Z|c~TI@JJn18-O)E/>~H}/OsnaGe2k6yu~JjrMY0-3}Xvv5E~>-bMrcyna(DWE|~8(689^f3Y-f=]m~0n1[JANEpq'KF$~*$W]OGZ}lzC$Vo~%/|f^0)pDUO{)H~~~~~~~~~~"
def wild3 : List Nat := eval% b90List "%`j;h3>LZA'1@16cDAdQ~$6djYFS[j610.&DkGZgx~.$#:#2aO+s0*/kZUAqq~$/L4=N<K[F0`dYfe{f)~2jg?5trK[x^9)W>-Ko~%)@[g2yW[9kChHe3|<~4J^qzx=j.mZXq0Rzw~$.a}d/PrK4`PhbwBI~'Buq7uO<qGC5[M_>~,rtM(91H6{^<oDd~,Z$reltQYO,k@?~t`mMxTAynZ[F~)#9q.@-FzPu~Bt,{5%%g)~$Mi/c/]u~'d/pP1~.13:~5M~%~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
