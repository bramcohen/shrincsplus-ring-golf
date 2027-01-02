import Uniform2754ChainWarmProofTraceStream16Q12S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "$rrF1Lgda`I]G3E'.1S>Ni~8[8&_(u;5fSfd[[y$uYt>~YpCw0nGTLDh?3pCC(F=_~=@FR?<2&Vg]>a&nVO@;~(Z3.<468;b|h%}&@Zy~fM?pCyP#h)Kp}:/]~(XM%z.Op^l^OZf>~>ki+u5qeuh@}B~~~~~"
def low5 : List Nat := eval% b90List "$P7gk0A[1CU3>I~$T.B9{h?(,gLZ?~$,&c?lRx=hRp1I~{8X&f2]ZsCQ1E~`NGA#d#J_@y*Q~@rGLY}VO/#;KM~&lS_DUK5oOlC*~%89O[l0)aND|~*y%HxUE+r(~6y*d}V_9~~~"
def wild6 : List Nat := eval% b90List "?Z_rZ#^./pwq@y~)WNl)w{_/zoJY`~$B$Vnj5e($@rh:~{s>W{e%oKm$*;~`Rk|oFTxhxcR8~@rr|k{`x'&$Y<~&lWNx=OfrlY@*~%8OD:ZZX*Ns]~+rqZyBB/a>~%;v>'[j]>~$u,?})};~&]7z/X~&,?`"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
