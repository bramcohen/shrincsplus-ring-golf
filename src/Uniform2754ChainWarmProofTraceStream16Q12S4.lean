import Uniform2754ChainWarmProofTraceStream16Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "<:0mC<1e0J(b&DXTm+(7X%G~&#:V(xJ_x|pMU@A#bk}O@z4~*pci?Nu:F[Q*nq=?`S4U]C~&bY4sFATr)U9,lx$3q+GY~mk&{J42PMSQNW'U.(>&~,TP5cgYhPfxTe@W09<~mWN@Y&bm{oqn|c>$~'7Ac*mxT]s6{jqM~/;zN+zD$;)H,8~~~~"
def low4 : List Nat := eval% b90List "$fA53GKm*^*QVb~$o|UEDdKiYwWH?~$<B*QJBqSrTfbV~$++*Td@3:zwpC+~d]_L:lrYn[['3~Zo}DDpsn0OX}e~B*X?oF%5GE`t_~%1$`>gTTI|jE=~$2:K$6:N1Wz{~%i?9N`8y(5~~~"
def wild5 : List Nat := eval% b90List "$i.1coDtFy]{jZDI~D1g^PM'7p)XgLg*~$Q'#0IRm9M}qs^s~(W&{`e+6OAm{ap~$8USdfuV}d?Kb{~ajAUrk#_5;AQb~B]vQ^OCKmT=$/~%468{M5z?})Fo~$>A&`?4Z@QYt~AK+;BxoI:%~<^y4Ske}t~S.Wd)kr~L<}MP"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
