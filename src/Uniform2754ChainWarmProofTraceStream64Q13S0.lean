import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,13,1,49891345432863634314724606,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~0n=ndF1VXywLu~C3=Nm<Ssg)Xk-~2K06OzLfJMd7~,[r,-4>(eZ"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "%@bzEM;Y'fq&WQ/hN]H?[H5Nmu6LV~Q_HYX[?(Zz::0*WWeYg9o;Lz0|&C~$4yuee%0{v*f/U3ZqBB0v2q1r,%x~fboz{c%TkeS,WIu}e:|nwBuuA4~7];0HP9bb%+1)'m=Mj{NF<'*f~'$1N&SJk(#q9MX?p9^s2fp{)~SP99MiOO1^tNrLH%>U6%n*~'bAy`zM,pn-;#ql0f)<3M~@t3n6rv1mF($-6+d^Ws~$Sew+VC-/+nT,%Y}I1~(+D5bTJ|&&RWpc0`~.%%9nx}?$QQI|d~~"
def low0 : List Nat := eval% b90List "~~~~~~~'YbP]@TQ>@5EhQ~.<D]u^KBD|0]Q~8U%$9n]/oQvjz~~~~"
def wild1 : List Nat := eval% b90List "rRYn,>vmZ)*r7nV+cxy~$53+@(uJJebNc]1tmq?k~f=].:sm8rR&K3)<m:Y`~:m(ne#YwJp8CPa;R`JH~(UNbfFRjCUB|d*=+ug(~sc9z1lYK<H)>h&XYSi~+m-[Dq2-}e2?6O}Z<M~`FP>zPQowDcg&P^kL~&%/Dgly*lP><@TQ[>~*w9AU_g7hF}{R+/o~+d#`C:By4GfL=UB~:unp.]k<DqS_M~J4wno(mAKbx~@+%%k*x^C"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
