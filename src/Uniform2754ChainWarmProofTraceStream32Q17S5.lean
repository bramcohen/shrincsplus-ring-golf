import Uniform2754ChainWarmProofTraceStream32Q17S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "$MJjddKMf7T}WtQUG^$h[Q~5TYh[}V%3Ss:/aQyN`qc<~XtpYQDhe{I'j%vhIs@7W~G$7_SD4`<Z4Jf;@Cy#`~/)evSaGgXCyY(C1E0h~%RY]3mn9q@{xt`%fb~Cu?^Je0Z_.AXVCw~%tNZm0j8lA$#X:~~~~~~~~~~"
def low5 : List Nat := eval% b90List "2taKNK5],]4Q$7~184wYD+A*zZwgR~4o_mB=X&OUcvYy~,e{oF^4.f`d>6m~+25|S-iyukXi2[~&=zepbhBCzPQh{~[O=me8.)'P=Qe~@^#jGKJ<G4#%~%CB]C(xS,C$~/C^*2W?#j~~~~~~~~"
def wild6 : List Nat := eval% b90List "?h48^n*v(3JD3?+~)/@t%x^Zn7Rse4/~Mwf1C^.z8>,=}l~-GLd7B1Y+k$HSX~+70*Y1mCdwf:aG~&>V@9x,FQs3f5u~[TD^Xz:Z9T<1,~@{URr^>4q;%A~&[*7zQ)-J;U~%|vR)=?bcp~%gF$_Pij.~5-t{_cM~$$o/kn~&uFw~-x~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
