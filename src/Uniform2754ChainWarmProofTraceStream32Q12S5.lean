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
def kept5 : List Nat := eval% b90List "Hb`ryC=A9SPMv#J1([z=V~'S'aFBNI3wG>2MF|MfFKC~/mf=Mz|'xJ^%ZIn`PJ+7~(TlKANd2'D(f?xtSug#~$87tJLx;>U30P1Nc+B~2>z}h5C2(rB$tW'J~$78nPAzR<T_Zbb/~~~~~~"
def low5 : List Nat := eval% b90List "%p)FA(qjY%0<nM~%x#R_([J>U?qi]~%_?l8QN@,m/MBm~$}nu5ZMi2C5V=u~$=HmW@H=W2S)yf~D3rQ}W'w;eLj'~+FJIpWZ7Xd,6l~OCH9CQcIc|m~$fQdkbkwkm~'08UvY6/~~~"
def wild6 : List Nat := eval% b90List ",Nk>rP9|<)Uw{M~'Q^?;c3O($7lwT~%i5G&ne55X@Im@~%#?O)Y*tK}?|qs~$=Jw916S@;}ISK~D4#:wqb&zOa?r~+FK>ad/*1rUT&~OH8Y?hdc5EB~$xboulAb$B~P<rPJ&}L~I+q3'ye~ku]zL~aZ?"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
