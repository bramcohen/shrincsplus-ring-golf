import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,15,1,2690730259613383279218683,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~llU+p:W>}[iv~kr/Mt^xzff/O~A@/=n(73m'R~Bk;I%Kg@Y"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List ",PA+x[T9]=ojN?/|+5YY,`[wL]g.a~&3xLxp^,>|tl8;w5FBYvUp/=ej>yz~.v+o%&_Xg7daPn02O,4.Xwu3|A_t~1{G@M1F0k:hlXeN%@>u?:59'#kS~,kNO;C7L$/5(%4|p{lV&&yaVi<~'PJwWJ4?Er}E>Xxvfrp=SB>+Y~$N<PcP*CjKx<Wi/22bt2Xn1X~D'O$Oq9m(3no+a6Hj.;3lv~(yj?d2t[99=+tw0w,^E6f~pH31BKWB1D3*^=P5QD*~+5DTtcl1MvE0|X+N_x~`Z&txs;Wryb(n#LT~&U465X>`f?lvu=a~05K+eOCEh]+}o~~"
def low0 : List Nat := eval% b90List "~~~~~~~~&=>K4l4F(6MjJ~'B&L|#$hPGPxm~~~~~~"
def wild1 : List Nat := eval% b90List "(;r5Yhd(+mJ'VRT'_nDh~+??u(f(PIg_B6C}t$v?Z~(p4/Ga/&H]e;_B4>#bJS~%I7P&Iso06NxYUJusY/[~_)C8Iag]u*u&4Wb1Tan~.c;@[$xYRxgri2SIx`P~$DS@VUQ<';Lb@1O,ZkL~.Xy`=PK//G.6L2y,aI~Y9_WvWFkY{[TKq>9u~$dEH<I+Lq*Hf1n7;c~$}m@wC02s%TYCrh<~+3Q`_iBSA'VDXC~<#A]OtLaa[Q}~Sv91e$(n4h~_<^b&5,,~D[ruW%"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
