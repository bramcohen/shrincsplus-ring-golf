import Uniform2754ChainWarmProofTraceStream32Q12S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "@B&`O|cA7p<0}0im+Xf?_~&ZzEziGs_HC0:got/e'VO~,U.+4/d029nO9t(?sscG~'SDu)(=Nym6cZ0|G4}4~$$AsbE_&/V-tuC<YpW~/+]'X-|gL_Le]eG{~$&Y,<5p<}?WP0Nd~~~~~~"
def low5 : List Nat := eval% b90List "%L?M}-'[kG=DS}~%S9yF0<d,Sd5L>~%=_Fxmrt)FnENf~$eQLo;i(R|O/1w~$-(/ClBYvxC@R6~?/^s}$9d-(ZwC~*A,Ex+nH+H'-y~Ii;}9mYB,:y~$V>/LY}^+{~&nBro#2%~~~"
def wild6 : List Nat := eval% b90List "+4v&C?'M:Y`gmv~&u9-x-lqM;ATp%~%F>:n73mfHfU[4~$ex.(8p&@'DC)d~$-*#3ju&8orCe<~?/iEz.rLzz>:A~*A-2?u?$bl*#5~Im]]BE2iCAJ~$gwRMbo#L]~KyA>^y>O~EbKUoyn~glZ:$~_;D"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
