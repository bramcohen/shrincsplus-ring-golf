import Uniform2754ChainWarmProofTraceStream32Q13S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "$eLe_]Uft*|a/GXXmL=$#u1=AZU5~9{6U}cXYx}K^xs).9It,d$ZkyoP~TgwR1|9Yv)+icV1e</kb%|yy_3~9[4GB%Kmz#u=6OujDpyZ[sw6L~']G'qU,v_Se;JH;9d.9eR<B2~YDW=rt'ZDTZFNZaLN'9@3:~'X^2EeVtX5ySf({w1d0kS~<P|A:f(CGC^]Kq`l>do~$'#]O}{Tv21.$GFMb?~%i/hwictgLE5W_v?~~~~"
def low1 : List Nat := eval% b90List "~~(QZHk<^c<d#(G~)0:q0Lsp$o_':~1E/r,be+GK[3H~GAqEO8e+DB*+]~/ATP(*]LFTa4(~JaKJo2*}VWM2z~@5L0=/tC]]2w8~,`N@Mk.Zg.$mq~~~~"
def wild2 : List Nat := eval% b90List ",1Xs{W1r:.Zs_PhKdTJ~)];dYv+|$wlxr6*'@JO~%3n}zU{FEvT0sKhZW[o~Y#Oxelt@6sb8YXN5mf~.AS<6')shDCY&:GB+]~$FtM}8x3t(84tFh2AN~/[5,g>&57bprgy3q[~gx7OQ2ZR7[]W[H9j~%q?)%r>(Q{Cb'%<c~)B2<:?&zw>wfmr.~(u*8:<vaWq&B}I~4Z{}mEp@&c`I~?xTnZql^p>~9:)cygJ2"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
