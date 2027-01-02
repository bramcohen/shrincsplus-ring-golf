import Uniform2754ChainWarmProofTraceStream32Q15S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "0<CTjA$`iqIiNU4(uhR&0`K~$]rfZiHaY_HE{T1.,i9Ubvu~'S{PMIoC(PKt1Fs7^`r>x$~%_1''1rus*g%qs76Qby`W~hmAw8XmsV{/WZ<>{y3t~/zk.cVz.?dM<y;N[Cn~$JX;oldfdQQeSqW|*~.wn;`.6cNU&N6Gc~J+0{y*h>($Y*R~~~~~~~"
def low4 : List Nat := eval% b90List "+P|pp+JV,r.z*0~+T4g(f.A=X/M.q~,]`Z4^@_Dlp{;]~)]m,]IO1w2QTsF~'{dPWUMy7;y<N:~&#H9xwEbn+0Dvj~$gm'@j^V^e)I_l~/1&HZ00Ver>nE~(L&2C($8o&+k~:+^`#X3PFz~~~~~~"
def wild5 : List Nat := eval% b90List ":&l'Cs>mf32hmxjf~'j#IX]5/d^+I?lQ'~8mmD?9[1jXMVR9o~kgX7}:o{_9)dFo~0&fQB1Ujew16lN~&v@33l4WONWGVw~$oD{[O+pP),'oa~/]VuG$WZV#Fbl~*?MRf<On+O{'~'Ej4}mLxCbe~&tE(G+_Wz4~60qK))Q5~a^,QEY~$T[%f~%00~&"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
