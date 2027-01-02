import Uniform2754ChainWarmProofTraceStream16Q13S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "O29=S[;ny(dJQqv3JOxsK:P#+z~(CtmCY3Yje0+HUdt]P/:u/U_bF~17OBtXal,p0t[xHqo5{5>PB?#~*Ko_0i3UI^kG.E#q&@BINHDY~$sNYw`9?GF@aqS)T/$Ykb10~<n?7Zp]VC&OVl6+LL0E^r~%Z<[GS3%r`ncP&j{j}O{~3Wvu3LC1;|'%8c;zN,~nj@Ysz{40w'R6DyO~%X[}(Z_B,'-wg|L~~~~"
def low2 : List Nat := eval% b90List "YF>y^1%r].NyQ~REe]0K>;RJ7:A~^Rw=0CvY9p(SC~mRe/VD3CZy<,U~$1[[N+I^_1%O&c~$%8a_Iz8s^Aq$#~PS}YORYV^q1:R~L:0U9nh[_o|%h~48++|<}sjS462~(0naP}{ZSyBqU~~~~"
def wild3 : List Nat := eval% b90List "b*y+W&t;.'fkxX]t[M~>_WAxEc.7Gk1zpX$|R~%W`'Ook3*7:E(TDuUb~9SA?nj*KQp#y8/Tp{~&L4UvH},uCcs5l=tQ~Kn>b}dnqU_/KRYXY~&m@cPc=L;NgJcF;u~93r9uVRV^jE(H'a~y9=Xs:HNODPpa?~%2McZ+[)0gi,9Y~$|z^h.GDWcCj>~(j35;(@F$Ak~-%<wzoM9E~*qnXpNA"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
