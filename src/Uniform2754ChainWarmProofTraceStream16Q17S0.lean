import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,17,1,4400205352908925007059617,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~~SBg*{hVGu&`Q~$uixO<aY2dipO~*`Mxo1H.f||~1O3d@*V%P"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "9AmSD1o5(L%8.&;R6Ut-d}2rHc/($~-Pqbnbm706KVN`HB00K}gJ2}BO/+J~]jPS?kU-QoPd+5]@}MjW(uQ{J|D^~$]xuanLSAbm9l7y[|:WGo_}^A+ua~%Rq1,#%;kCOyBwEL35,|=Nx4B|1~%`ys'0(mUl?z/KM5Tp8B9fybG$~%*OiWUKKR,t=TSrvY5Nd3mi7^~$8X-{EZ;3q|f]A4XpQ9?HKyC~Vve+AS(BI>rF>Li%v[j9?@~6+t/24#qL`52T_QFu6k>_~(V_@M}N[;YO)M<ZoQ#gp~$<h;&X<Rh0qk<M9F(9l~7t>w)NN<,K]T9Jbhz~%t/AD>dyT/OMCL2K~=_%,x(DJr.q,8'~~~"
def low0 : List Nat := eval% b90List "~~~~~~~~,Ca(lcV^5AAuk~(yK_<2t>81RX#~~~~~~~~"
def wild1 : List Nat := eval% b90List "M5=hjbw%*dv;4./5g_'G~cDIY):d$}co[4h;W.IuM~MM':G&2t,0k#z9MN)A+3~3f5(Fgr5,+xC/CwN&0M+~'=T3aH;[l=YH0QF3-Vh-~gJ3r)kD{j2,o-|@PS.H~+*#P-_a*BklM6P=t{GX~^e6|/Y/tDfJt]=Uqlw~&%Z|{&,j(0q]ma_/CF~*xrKRp[tU;fwQ%)R[~+ZP1g}2Pr+MAv:qQ~L:Pmvtr(quo|pK~$bIILF{KM/Cjb~'fhi?e#8xJC~,fwko,lZ1~0s%-QUY~/:,@o~((["
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
