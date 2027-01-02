import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,13,1,768205702724696430747035,Cube16B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~~"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "8VAFC^k2%>;|dyWO'M*zegS_D^L[<~+`(A<_*6iYE@^R/MNn05&Zzq8S2n8~KH)$#'$g+T)sQ>p0>o_Ty'XzI4,7~r8L9wAUjJGVM7_d>Gkd:*'2(9E|~{Cg_HG^6'Lq>y($W|R]RYd3i,M~dQ=,EK_p85Gw6h/d1H|[9V8i7~DuE9L@I,FyhEnLRQgf+B)O{W~0H*0Yrc+T,x&z%#P}s`]6d>~&K932Hi,abN:Kwcosfo(9V~c,SCDf{<v`0lRT?4l&Gt~+|lm=OZMP?[Gl:lIK)H~sF6oQv*vK4'LDxya[~'`gf8P%*WxC3<,)[~/FtZ$nCR2GN't^"
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "{,8}/sM/P^zn]LYHk9I~$M)gxO}A/Vn9kUYMOR#C~|Ocq;o<f#d*ZWb_c4O8~FS1lTZ?T=9n>)d+5.O{~+q3L/=B5&P;4|;%k;=s~$T0Cr]'5%v/L1[@Rh?$~4CJ6>Dr53)0xbT{i>X~$?mG@2L=?wHD,M6b^R~({eN^:6gQbhZSQ_bt~3?lN?a4j8j=P6Fxe~4(`T8|7^re}]wWA~Eeb0gg{5sDsm`~NV5rlg'IH12~<P#@4l}Ta"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
