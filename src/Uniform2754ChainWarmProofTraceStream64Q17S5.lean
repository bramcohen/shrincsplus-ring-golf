import Uniform2754ChainWarmProofTraceStream64Q17S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "MnCcOY2(C)(D$&mQHyt7_~(q.s_{(g3en'6}[3R=['z~4miWT;Oo>GEw]Aq5/9/l~/,IgjyCAVz|'eUAjhw>~&aR`mzG25s,rHv;5i.~hi`i+b7X(SAt3u&>~,/oKrXv2?IT,bW2~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "(POGlAp:`sD_[s|~(`NU*ne+>`8dpcK~)*Wu=c>zg^y<$jn~&>snQlEoM47>`Ex~$tX]NMNZY&.M,ES~aO*+965s}(Uwk=~uoi<=D^3z7Atm~+KdShQlAo#lz~`1*u=yvRx3~&Gzh4dLyc~~~~~~~~"
def wild6 : List Nat := eval% b90List "4`%}W``dw]]&{=$~+ZP%W?XN<iAi:5K~)>XVabRy)3i?MU/~&?iT,6NkzQ7.xEP~$t]<Vd`tdk'^5}f~aO?#sd<^w7NH_/~uq<+aF}:9g|bK~+T*mzaVnwP2i~$$tL#2BUFa{~o59Qd$qh^~hPM:nmu{~'t0[4&M~<8JzZ~$$_s~%l~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
