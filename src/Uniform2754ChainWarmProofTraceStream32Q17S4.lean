import Uniform2754ChainWarmProofTraceStream32Q17S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "2W7FV&Zy?e3{q{m{Pg6o+O-~%3DXD9=N:-JUaU$su6)Zi|9~)A?'aucVDpP>+ixWQ19gkn~'6}tK6HmVkkFf14BHseQk~$H$*f)|-[{?<<r.3at6&~=Q^v`0WBsY}gV?&Ad^~&n>WdZ$j2cPMxGn+T~G8e.=nbIf|Ns_7c~%N8.`^cJK'=ppy~~~~~~~~~"
def low4 : List Nat := eval% b90List "9l?FrP))+mYe^4~:5$w2iJuQMRO=I~2n?]dmvwpQa3nb~2SzO,H9y},1y/^~,vH[Ami9^:O5{t~*{s``j7$kXPL$&~&#6Z+PvU)s$Zw}~Wd:Wu$c-&M|T_~;vtx=},I(S?r~$KT#JvM%{.^~~~~~~~~"
def wild5 : List Nat := eval% b90List "$U3+K?uAqD$G-kkxO~BU7^EP4W7rhLIzXl~$XUrsbf(1sH`0>6H~(>Zzp&bMKqcxSmm~__-U+<4;MG5ft<~1BDXQ<F?V'ow*P~&XnUu^SXO_<dQu~[3`[H_qaK9M>V~I<Cz|ie^1dYO~BX;Urh&x+eW~@(s[X'NL_}~%.X*v?M'j~-jo#e8<~L;D|G~$<IC~%O~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
