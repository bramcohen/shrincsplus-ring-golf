import Uniform2754ChainWarmProofTraceStream16Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "<:0mC<1e0J(b&DXTm+(7X%G~&#:V(xJ_x|pMU@A#bk}O@z4~*pci?Nu:F[Q*nq=?`S4U]C~&bY4sFATr)U9,lx$3q+GY~mk&{J42PMSQNW'U.(>&~,TP5cgYhPfxTe@W09<~mWN@Y&bm{oqn|c>$~'7Ac*mxT]s6{jqM~/;zN+zD$;)H,8~~~~"
private def l4 : List Nat := eval% b90List "$fA53GKm*^*QVb~$o|UEDdKiYwWH?~$<B*QJBqSrTfbV~$++*Td@3:zwpC+~d]_L:lrYn[['3~Zo}DDpsn0OX}e~B*X?oF%5GE`t_~%1$`>gTTI|jE=~$2:K$6:N1Wz{~%i?9N`8y(5~~~"
private def z5 : List Nat := eval% b90List "$i.1coDtFy]{jZDI~D1g^PM'7p)XgLg*~$Q'#0IRm9M}qs^s~(W&{`e+6OAm{ap~$8USdfuV}d?Kb{~ajAUrk#_5;AQb~B]vQ^OCKmT=$/~%468{M5z?})Fo~$>A&`?4Z@QYt~AK+;BxoI:%~<^y4Ske}t~S.Wd)kr~L<}MP"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "$rrF1Lgda`I]G3E'.1S>Ni~8[8&_(u;5fSfd[[y$uYt>~YpCw0nGTLDh?3pCC(F=_~=@FR?<2&Vg]>a&nVO@;~(Z3.<468;b|h%}&@Zy~fM?pCyP#h)Kp}:/]~(XM%z.Op^l^OZf>~>ki+u5qeuh@}B~~~~~"
private def l5 : List Nat := eval% b90List "$P7gk0A[1CU3>I~$T.B9{h?(,gLZ?~$,&c?lRx=hRp1I~{8X&f2]ZsCQ1E~`NGA#d#J_@y*Q~@rGLY}VO/#;KM~&lS_DUK5oOlC*~%89O[l0)aND|~*y%HxUE+r(~6y*d}V_9~~~"
def wild6 : List Nat := eval% b90List "?Z_rZ#^./pwq@y~)WNl)w{_/zoJY`~$B$Vnj5e($@rh:~{s>W{e%oKm$*;~`Rk|oFTxhxcR8~@rr|k{`x'&$Y<~&lWNx=OfrlY@*~%8OD:ZZX*Ns]~+rqZyBB/a>~%;v>'[j]>~$u,?})};~&]7z/X~&,?`"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream16Q12
