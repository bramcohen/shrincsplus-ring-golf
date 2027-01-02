import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,14,1,1973034496424497208821206,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~(EJK5B#+EH*$}~$f5GT+:`3NC2u~$y}dBSL8b/1"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "+[wl0;<sXFJasMg/gTWu*Q'^bsfTL~%kM%GRz[zWAB]I+{zNiQvFptP.'PM~,7@mCx+}P.67IYp=|rWqE>N|bVp;~/%^<z++tEVerH2iI{vfob?R@ly7~*/'5$Y[7GtTSn)7TYtA#CTuwkl~%|XqkTasK{2?whNd/{W*n&'lr~sOs`2^yAI}ES@fXy{Yur(uN~5'dFPI;]<&T8+_()Q;&V2G~%inh]b?IP7oeCOl#b(h*u~B/WjMs/hD=(ZHyI*9Yg~%ezWDZ1q&DU&?tAZy*~3t67sn}ZR#16K9d.~d3H>Vknw.S(ABd~~"
def low0 : List Nat := eval% b90List "~~~~~~~~%ML5%:U:NoF^i~>I}Ss/f7QB2W~~~~~"
def wild1 : List Nat := eval% b90List "$r$l|n6e%qi;_ckWK'BZ~%xO0#PB;7IC(#wbISa;:~%(hiKGW<%PAvL_;HlHEo~px;Ge3{OH5,^4&(mZ.F~8M9VWZy&#YjwtJF*=Ek~&i/*ZUPJY([PgnhoCZS~Nd8^n@(FKPbg*{aZUD~&dq1*7oU?5V}r:*.np~6^:sMzD.[Ly3)=fgg~Y5K$)4#n5^eG/Kb&~bcpq:yo$BmZtL)6~%=_8yJ.j6=Le)P~(*+(*.[l4}hw~)m64^<6HmC~'3GBO,*n"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
