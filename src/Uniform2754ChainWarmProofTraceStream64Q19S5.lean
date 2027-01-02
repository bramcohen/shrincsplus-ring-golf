import Uniform2754ChainWarmProofTraceStream64Q19S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "Z[nIU.dWt.t./2-&=[v/T~+/-5LEs+a<sF'8aR(LwHU~;Jfm'VSlR&E{c<XbBodJ~5,1(7T6io3Q/H)-*@gV~)p*gWX,pe'z{>dWlOE~$]EZS&Dpi@DHxj_WM~:-%3P&8$={&N3/_~~~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "2dF7^n{<*rufSjA~0%3V(N(mBKT'y3n~1_T2pEC|EFG71qz~*zHy#+cEEsWrt/e~(loYQG/4HgrmF@y~$a]0Y<U<xQ@vB3u~%PUjWZ@r)GX&t9~>|q)vD2Q2lPJ~%_$Efxz-5>V~3dWO`$|xb~~~~~~~~~~"
def wild6 : List Nat := eval% b90List "iHPGR}VTZZhl}eE~=:AM4Um>>W#Xj#x~2P-9/`rN|IOQb6&~*}QTOOJO/q`}_5y~(m##k:.V`]pCab]~$a^;AZ-P;lD)BJ{~%P_-P6L/I.zlq<~?QP.2s?p:BU)~'b6<p'w<17B~'kDTW:M3^M~'OZUscjjk~HcP3x*I~%l<Uuz~1s)}~au~'~%~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
