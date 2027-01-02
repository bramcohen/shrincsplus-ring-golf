import Uniform2754ChainWarmProofTraceStream16Q17S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$&>cvvv2)8DQ;24XkCA<p>y@~0|bwPUk)*4UIEA0enB=Sh[F~IFxHvEq'ZRxBhaM/D)e7=(~<gX_vu|Uty'0J]m?65`_o~+7A87>v%J8F0>7HuP,1<~$ca#w`Ic?vJ9{>ei2]`~9fBwm[+'mN7AQ`qqA~%<Ccm0t$f]>fB)]f~2kVgx,_^OTZ_w'~~~~~~~~~"
def low4 : List Nat := eval% b90List "5su2+JMosTyQMX~6lTeznv]yQZ0cP~6phQSg1R&rf(+}~.iz*930Ef<MT]I~/;5^OUFWqAY.Dd~(JoRyLugecLNzC~&Up*'r9.4G3|OX~$:/VF{:Jov{C6+~$OGDoZx<b.&.n~*[x|dW8II_F~~~~~~~~"
def wild5 : List Nat := eval% b90List "+9nZzHZ;M*ZV$?Mv@~$rI&jT$}WNZL*obsD~+NXJu>QOFtK}Z<oq~?jn[MF*D{?7VZ2j~&0b2pR}JT&(Pp[.~KpNbTx8I9swu&d~)j0T/i**v$T6JD~$L`D=Soan`A@IM~%<y^nLx#<()I{~$q$o@FqX`*OJ~$b*[)6L)efG~.r`5wY.mH~Yt)]Hx]~%;_z.^~)5_n~/e~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
