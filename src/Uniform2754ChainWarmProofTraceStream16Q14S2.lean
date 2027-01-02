import Uniform2754ChainWarmProofTraceStream16Q14S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "XbiaLvcuglBDr1J-H^>pbqZ_h'~)dqlWv$tO@[E?<,i,@=G@RLVB'~57#J=,R`$TKuHZr9|`z3,,Fne~-<rd)MYX@|o8x'dExZ@J/<C=~%oU6rpX'klS3@mY.8<r9}T|~N(;7oK,|BfcT&y(Nay}f'~'s[aaa9)e2k7Ay&He,2Y~F>mRs;;p1]<3KR)*zL~%(1AD'gRbPM^{i&*^~*^.8FlV8]Z:l]KN~~~~~"
def low2 : List Nat := eval% b90List "$v026[;=DI8s)B~%3|I|rF;m|T:_X~%EIj*%O@Wd{&tp~%LM]FSn|4I?Ala~%$SUq,7yTw<f=_~$AYYG,I/qwby>0~$0%|Vg.mnIi8>$~ZOK10.[OKVI62~EEhvWHh[UF9}n~%%$^WzeHD<g-.~~~~~"
def wild3 : List Nat := eval% b90List "%H*0hty8zkk$vr-ya._~$*0UCdraqAET](.DzIe~,4dB$%2f=%9>A,UUiN~u3XjYxrKPnEYBm]l&~/M;CElE=,PP:C+Udy~$]8KAx*[2zov|gns1~0h_D)'|8I&]D@txZ~t)u3GOW{+JNM^`'~&Ha$}5th$UC=3t;~*a#Ot,M<B@k&N;~*8}9vW.6):sE:~>pYy0hq?^oI~kwLJu2J/0~$9)H3+lF~sbgYm"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
