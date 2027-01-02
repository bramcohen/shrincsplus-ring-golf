import Uniform2754ChainWarmProofTraceStream32Q19S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "%L.aGQ>QiA2nIQ:&KX/Bl4~CBO;yEe2#f#vc`$WRB|hC~$*7X$3grSBmcWE^|grw%q~l'9=io;VBx)[n{TCH$>~>:LO*KYrPXnF[R%KZf~)RM}`3?qpbvTlRB%]~$+?WE>if|_mJpL,m~-H@=$DLvTY[[Ge~~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "`[+_U1(WWs@y7e~U&w/X<EIt_Rq*m~G^M5Th]n-64`P2~MAN{F,=m%XpKvI~<)vy7ywL5YNTaJ~/OM*iT|)<.Icm4~$beOnuD/s47$?.~$8O3k|-cCGjoo~-WIZ}k*S319~f];nB>E:K~~~~~~~~~~"
def wild6 : List Nat := eval% b90List "$w-?j/F(d`jMi3GM~I%$D]I={c=j]uWh~%5j32S:X$00>Pso~Qi1sL,HCu%B^.d~<IJ2T#{H3fPD(G~/SA=J_Hd7$e@2H~$c*wV+Wf^{p0FF~$:X6%;RR:hQ,(~5a$T7v_nXR2~6)4u/Vq&z>~4sab)4Ztz~$`#`lh:}~.0cp^}~_4]F~%f9~-~%~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
