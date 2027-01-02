import Uniform2754ChainWarmProofTraceStream64Q11S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "2']a^52@>$'A/$J:t[{.U`?[~$_>v>s;.+k6SurrLv7QYZlZ0~'4nfH3I3@y2Rb(3;`*4|8Nl~$kvWhY<@tbNAQD=M/#NUZn~Ci:gC8l<DX/{l#&.`PLQ~&`mmy]<lAX{5(g^*BMb~<+A=]+SYYc&'c.&p&~$3K}?2eK0j+yzo<L~%j>Y8PYQPJ[NFr~~~"
def low3 : List Nat := eval% b90List "$*8GkSYvGIE;R]<~v%3^xj.B6I3{l#~$#.{r1,oo.JCeu'~Tu_5/;6YRUk:,`~WxOq_I}GLCOB+G~;({nNMN5`L4:=k~.5;y8/a}^i;r$w~$vfLU3}gu9OYOE~9*Jk+<+z}v*}~Ip6Ck?,PHa~~"
def wild4 : List Nat := eval% b90List "+|h2x/%NW7<]p[T<~%+;[r6`oF}&S2ce'~.k%94T7jt{<GShi~$#`AUn>pB&^FNfo~^=4}Cu*0g<zv<F~;hpS=ta:siO{VS~.;&ozDbGsg.E#8~$w,[cEQYd=4^PF~:O}ksHy;?^J7~&SWodd8OEVM~%q'TZRH$L{~%h>4CCKc"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
