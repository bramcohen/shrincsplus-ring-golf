import Uniform2754ChainWarmProofTraceStream16Q18S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "$#fm@q0,#yNi2(G<1GMf;^T2~0'r<A92<4*g:`oNw^oker]=~I`dT'/m{|KHFtG3i`O7e:_~>>UpR-^1Fmz<L.4o;A#s)~,hI`U<<m[iO,|b-L^^c4~%4MWc6B5:u+YrE;|a?g~AsKGj];[G=H4.Ar+5~&Te+/WgS92oG=kB7~<Zo'2QHCri@zb7~~~~~~~~~~"
def low4 : List Nat := eval% b90List ">dPrlF.a{Hi%#y~@):BWqx1KGmhTq~>W1`MRev?6OR9G~7DNEaFhjNXx%0J~4Av6u.r$_5GJk-~+t=mW]GWDKM5fd~*%Stjs]`/hfWnW~%&0S;D{qQ,@<qJ~%eY2r%kZO,AB0~2hqlx925zse~~~~~~~~~"
def wild5 : List Nat := eval% b90List "3m&r33oyYbpTxg0?t~&sAc8E(g^^#+v=Bzm~5,1tq$S2`1fspo9m~`kj&e%KW6ez;>KI~)e9_6l}m*=hpoE)~x,$Tc|CohO/{m2~1(CChHu`iLN@)D~%O/]2L|Xxs>{S=~'NO*IKON||OlF~'/XAc'/(9ZZE~&p0`aL2kvK]~?n#2Lp8@.~$sUE_$l&~+Ywr>Y~@{X}~pq~&~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
