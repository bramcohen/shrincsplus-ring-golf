import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,11,1,39449749443630244342284215,Cube64B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~3#h8,R4QRWb.*"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List "%XZ]bWBF}l+.|w,4;SE``g{%V|z}{~RviAEWFLyCq&.S$KPS,ZV,|cBK;+~$,6I8;+>7fW}O3q;UfRQ9sIqi]]L~V'4xWw[7{b@D`V3x3:NN@ZF{`U~0Az{A0W*+TulU#d|S)[emovq5~$pjt{RK)5Py|YEU@q|t'hR'&~4Ka8tnmS}VdsKKkucvJ.gv~$/1gi#}`[t5?q}yy2mbe,~'a;3Jp+{18>4cn17nw4~0g<e%eC7)Lr(p9R?|~8Y;f%7eVHzXV|W+~"
private def l0 : List Nat := eval% b90List "~~~~~~~~~?FW|6(r?{T>05~~"
private def z1 : List Nat := eval% b90List "'C&FpHP(DjFb:Pb9f5b~({l[^(977%v/d6#hzq6~&_+P_qR;l;p7,#FIm`(~$?ObV01$Z8Wn8LZNT%x~?1(vAbN*T_Uc9'y{.U~'@&4FP<T}AX5Af.dsz~NFQ38vQ`}6BB8Zh0|~&7d^9OkIs0QRTX1$h~2?u1I{P|Qh4(+4T*~Hu%cu?q,'74V0Nd~KVh>R>#>B{WRp[~H+=ELa*QlAso"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
