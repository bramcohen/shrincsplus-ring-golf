import Uniform2754ChainWarmProofTraceStream16Q18S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "$2;IVt&ep5Lgf@MQ+|7;EA</-_c~1[pS(O;wW`.@u(;IWEBL[4-;k:~My{Uy%eap-dp^;'k|$nlI{li(~AyQH-==Wz4DytH^=}*OSH[VM~.D7w>}t/kb+'f3X-x`-lZl}~%]8xkBm)kM*@#DgZLqTJCM~IBggS&xsBOtQD['?JmC-~'V1^=:N.9a.mpXPfR&E~H8V@N7o5}ZS$V+6U<~%N,PdRvZ;J,jG/bo~~~~~~~~~"
def low2 : List Nat := eval% b90List "C4HyNsm$+C8sY]~?WZqb@j(DE5}B,~9woxQ}fo4-ysPg~9B_^k&CP=--|U.~7]#9PPfQ%&chgO~/q%x^P'$YFOzYL~.hd#qmKg,IR0tq~)cQ{AMiUfcyCeA~&'rA;>U]4}@vFV~umMr54C[b]q?x~~~~~~~~~"
def wild3 : List Nat := eval% b90List "$8NmPKm8Ph+4./$rcK+:~U]Ay6`,sEqPt2Bs.?Ux~(%AHcbwi7Q)IzBge*mG~Q@H]Cfz:<@O@^)4rV>~*/3%/)HwIMvXa:oV1i~x7u^c7*,}689'GR6`~*sH%E=M%cyH+Bcdb^~PxYK_8(3xNL#|F*A~$zvJ^2XR:kA8.]22~'KNqa)9UcW@6Bp|~'>N/N)ipjkIr2|~C<Y?#)Q-v+05~%-(JEPWIt@`~,_:b<#*&x~D^>4Wy=~z@T*y~$cpw~$v~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
