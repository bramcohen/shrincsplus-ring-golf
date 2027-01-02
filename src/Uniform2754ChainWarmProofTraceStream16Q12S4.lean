import Uniform2754ChainWarmProofTraceStream16Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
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
