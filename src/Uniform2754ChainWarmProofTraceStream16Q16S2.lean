import Uniform2754ChainWarmProofTraceStream16Q16S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "p[Du3(B:J]`^-y|j/?xffJBsMn~-.{Tfv,8*vJGQ2Rl%^Q_g2g&=V~?]<@H>',+/PHU,rn|&OCp*;pB~5J655&om*_rvFBVo5D5vzdLm~(xGr:wI'd2@pC}G|*v(0VW_~$4*B)0djEEOw:XTna&9^br~1fmYd2O,g?evuHweo*/;~$MHV$VE#A9>;_4C03w%~,qks8c,OKc#WoPj{K~S(>JT?S}TdIuO7f~~~~~~~"
def low2 : List Nat := eval% b90List "*e8|GztP=mgi-^~+=oE[X_[vqqS>_~+PsS)jRe{vf:zA~*1Xf[X3HjLmASh~'faD(`M&C80#})~'54Hdo5>:A6,uU~%zRf>yCd-HO#-M~%RVSuEaMm^U$xz~}-3}0[{8+oX0T~.fECSGFbMaIhU~~~~~~~"
def wild3 : List Nat := eval% b90List "6_o_PX#nlGz+EzS@SF%~+r=/WcWdGEG/DR;oGLg~qJ/1E{tq50R<g|*8Bo~*i@c8KSiBkN94>fZ7,~$4X_'?A98@LAV0Oht5~1-H$YoOskY4Qa#>+V~$?mwd9fS46xHO_ryJ~*ay:]Bwq9CH)(qS#~@UveA8`$x$+cJ1:~f^Js7KMXsCYU28~ceo,/rvJ][ks]~'%RUz|X7V2l/~4-a40rRh)*~WdI#(}n6~$86b,<8~$XwT|~z8"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
