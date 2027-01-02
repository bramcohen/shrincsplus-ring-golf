import Uniform2754ChainWarmProofTraceStream16Q14S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "%rV5*QUSXbDz-OMTo:^,zc~DeMC[R/Z<_QS'&y`*3+m4~$%iGWH2]6aUL0(an>BxDS~VOQB/P`(`'c`c=cyze%~0r`,sg:Q{k6hN+O{kY~%;Vfm($f.m-^D2q5_~9P?82_R$gZxF0jP~$^r.1sZtgAiIeW~~~~~~~"
def low5 : List Nat := eval% b90List "%aSA{i]YH*&(?,~&,=S||I@c)#|o2~%wTB&MU|#&ic-3~$Z*:y1ObvL;a/8~$;'}=O@(L*/=Q.~e?;9Yb<je;>o&~.dYO%(>4h2L4Y~0=N3<9_LqFN<~gDz&FrZq&c~%aplwF42Z~~~~~"
def wild6 : List Nat := eval% b90List "'_up:#u7IobHCMC~y%Z+ExMu0o>]Bt~)TBo5^K4CPCf]=~$cOYKk=}?^;7s`~$;kc=YT&cN*Iy/~eGVfpnVv0:_=)~.eDzqK*)Sd%.-~0A{004s`#2#_~xYc|0:7[rC~LA45iWC&@~GWsgS5),~$UX#H[V~'%r56~)<(~)"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
