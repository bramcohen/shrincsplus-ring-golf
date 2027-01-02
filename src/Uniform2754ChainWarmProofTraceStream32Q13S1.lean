import Uniform2754ChainWarmProofTraceStream32Q13S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "$eLe_]Uft*|a/GXXmL=$#u1=AZU5~9{6U}cXYx}K^xs).9It,d$ZkyoP~TgwR1|9Yv)+icV1e</kb%|yy_3~9[4GB%Kmz#u=6OujDpyZ[sw6L~']G'qU,v_Se;JH;9d.9eR<B2~YDW=rt'ZDTZFNZaLN'9@3:~'X^2EeVtX5ySf({w1d0kS~<P|A:f(CGC^]Kq`l>do~$'#]O}{Tv21.$GFMb?~%i/hwictgLE5W_v?~~~~"
private def l1 : List Nat := eval% b90List "~~(QZHk<^c<d#(G~)0:q0Lsp$o_':~1E/r,be+GK[3H~GAqEO8e+DB*+]~/ATP(*]LFTa4(~JaKJo2*}VWM2z~@5L0=/tC]]2w8~,`N@Mk.Zg.$mq~~~~"
private def z2 : List Nat := eval% b90List ",1Xs{W1r:.Zs_PhKdTJ~)];dYv+|$wlxr6*'@JO~%3n}zU{FEvT0sKhZW[o~Y#Oxelt@6sb8YXN5mf~.AS<6')shDCY&:GB+]~$FtM}8x3t(84tFh2AN~/[5,g>&57bprgy3q[~gx7OQ2ZR7[]W[H9j~%q?)%r>(Q{Cb'%<c~)B2<:?&zw>wfmr.~(u*8:<vaWq&B}I~4Z{}mEp@&c`I~?xTnZql^p>~9:)cygJ2"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
