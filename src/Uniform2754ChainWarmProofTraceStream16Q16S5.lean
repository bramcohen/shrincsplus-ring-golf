import Uniform2754ChainWarmProofTraceStream16Q16S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List ")W90egY(2j)eqvE5(22d's~u5*E;?'6;gBI|5wMC,;/m~%TO%)xYYc/2lOc}sg7SkZ~$XMr'QpJ$49>xkI6SAyg~OuN+Elh@/=tBiAigrV~+K_/m?W9qMpZ1otu#~$.*sb.=S#H*Wi)8h~+eq95[_=5qDUad~~~~~~~~~"
private def l5 : List Nat := eval% b90List ",`w%[@=C|3Oc%_~+*F^4n34%:wjje~):R*xrh0@QTBx.~)7hdAXezR['W@_~&W%KLd{<'wamTx~%;=nn'1?&Q%[.:~ckn}dFhWn$<D+~phRzV|G*KJBY~(FK_k31xot^~<hv,%mqxO~~~~~~~"
def wild6 : List Nat := eval% b90List "Z_/NOf8bC[62x&@~/;U7G.7G2`A]11j~WRt?@QT#/2Q`s}~*H<yQ{]b/T+#j#~&a/0SH&hrSZ/ry~%<JAPRqgGv%I#9~cu>EtivArq+l?~qE%<+t/fBAh5~*db<$iIm^YR~(M787{E1Og~'vDi?uVen~?@IlvHy~$<M&UD~&oJ[~*w~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
