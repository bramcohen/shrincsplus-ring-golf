import Uniform2754ChainWarmProofTraceStream32Q15S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "$X[5&C{kTWguv;hV*uxFgkXv<~6u(lz*8R%'VDP{*FAU#77w.F~XKk/3&jiGCn8y%P,|pcj6nk~CC{XH7Z$]N@]quOa].Ov0k~,98awUY:fT{K3M,:b5H0j~$`}$(pe4e,bDxVXIuy5|~6Bhqnc|svIY[OA^R^P~$[#P;BW6`L{}0&OcY~,BPshJ`q*dd|Y1{~@.(}Xd}bNM:;/~~~~~~"
def low3 : List Nat := eval% b90List "+_UJhx}r?<Q2A=~+R{_e>gAOYQ'DC~*D&2*=un/F#N(M~+@e^thOSmGaH=B~(aS+ar@yCB2bY2~(%D&`Z)?hr3uyq~%z3{fn#SU]{nS:~$OInS7q@U.:;x{~;LR5Tw:Y]a$Po~%koO>[DO2:St~~~~~~"
def wild4 : List Nat := eval% b90List "$&**}0id3Hw)IRFo(S~<6o[tB}M^J/`8;y[/~$J_(^K3s.oCKv3Cg_~)u2Hk4TtSq8[=th3~vG:'c1p+0eUtwYw~.]O/WAC9I/#DeI)~$$z<9,wH7:t1JpE~*4#,DkKv9PG*{L~Q)|8pki'G9{3I~VoX4W^F;Z=RE~Q:$<RLY]>51~%E1{2A61)x~*xHdF)VU~6%d,=4~<x/E~3s"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
