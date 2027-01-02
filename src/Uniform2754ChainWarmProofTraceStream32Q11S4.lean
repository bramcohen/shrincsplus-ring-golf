import Uniform2754ChainWarmProofTraceStream32Q11S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "&w<4Y'S#KF3LoKz|GN_?;Em~MkoJoa:JMCDXrySs|L(b(_~$5Y/)*0n4qc$T5D76<.w{[~QTqC+aa,M0xyK0IL0eL7~+}k]g*8t_c6Cr(JURcS~$%|H>fq5&?1pi<=I,J~)fLEl_n?P)b>b16F~@iJ.Dmb^YBW6S/~~~~"
def low4 : List Nat := eval% b90List "&At;X;gV>Y4]F4~&m5#AikOlj$`cL~%(pq_zJkNA3wIy~$}YhDh4jti]ane~$>pe@;2C[=A{0[~i_&D:8(J=$vak~;a`GG.<mV%?L^~%4J5IMe=icqU'~):@Ds^I2_Z^~/<f[gfjKA~~"
def wild5 : List Nat := eval% b90List "(m#4Yzo;FzsWqOy~$4yp/^sP;tPQ</O~)efiYD_g5?6g'3~%1D83|jdz1#:|{~$@H/:lZk)fb71*~ipfb+m;U=AM%)~;c?}yjsrbL?,?~%4S_5`4U/Vy]J~)_.p{N(FY`W~$$5IER*>,_~mL_O0Ngx~jyvLce"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
