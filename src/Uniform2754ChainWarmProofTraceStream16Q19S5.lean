import Uniform2754ChainWarmProofTraceStream16Q19S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List ".O]0D>%mIAGTavw9qi*[Ka~$aQd2=Z-zo#?']dQQ*BXo6~((aMjwHcq0t9HK]MSI`bh~&h&7=oDN,xG.P4Nx6VC}~$I'EeLX:bF3&vF7lcbU~Ab[peomv`n@zq`yza~(0AjM|0-.NpV9|7w~XwurUD0q>K&DIo~~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "[T[:W]KO%W-]9O~`:c{DQ^^^$hC6$~K]`,6-:EXl/pR:~C_9eOSkKYv%781~8,OX@BM]/.vO['~0O%2-7*Q@vBimm~&{BSm@uXka3[Ic~(m{z^Go7xaCqq~ThQ-bdr,8Fy~&NO;<HB/.5~~~~~~~~~~"
def wild6 : List Nat := eval% b90List "+V|&<mQrt-,PIzU]~$rP;XIyp_-y5<bED~+Pm;0wpCAC(0'zW~WRmoynpS(5yQos~9e.b<urN$_pNSD~0b-)6GIo->k'*(~&}&O4RDF@It^EX~(wmy:kWeh[uUP~{ca0MF(0dP0~}FYiEjdS5C~wo5@5uv?-~*m3)VpqC~W<9w^2~&*QR`~/nI~M~%~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
