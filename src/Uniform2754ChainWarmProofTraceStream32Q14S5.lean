import Uniform2754ChainWarmProofTraceStream32Q14S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "[2x``hBTI#gs@CPfGzyes~*?e2^aLYVA2QgH%FO+^=:~7-]yWd|O3`2xNh[)bzG{~.0c(@+Z3E8_u,E=3Tq+~&#(3+VJE:/JCCfr})Z~O3^p?iGGODE$IPp,~'p1eo?$kEGH>JjH~7A)u[ndk{3|*#~~~~~~~"
def low5 : List Nat := eval% b90List "(jBqQ5_P;pw-<9~(7re[iIteHp(YV~&VRlRnVTOl6=+]~&8i=^sRs,/GB(c~%*5|B<=?Qkj:t3~xM]KJhr^=U:ts~4&f${o-x[p8Z8~%r[Ko4m^e})o~1Tz@2AL{',~W6BWM%3>~~~~~"
def wild6 : List Nat := eval% b90List "$-uz'T-0epJ8b5A~;E5A(QF+/L-$du~'NnwJzgv|PlsRv~&;;bXop?qLF]36~%*FqTctMjGyPgw~xOO}fn83-oLV7~4&u2<,D10Bj};~%sY,*S/)jLq<~5=4#s'pWdB~+z@eE;$hG~*wukPnEh~AN%w-Y~r_Mb~$CO~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
