import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,11,1,39449749443630244342284215,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~3#h8,R4QRWb.*"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "%XZ]bWBF}l+.|w,4;SE``g{%V|z}{~RviAEWFLyCq&.S$KPS,ZV,|cBK;+~$,6I8;+>7fW}O3q;UfRQ9sIqi]]L~V'4xWw[7{b@D`V3x3:NN@ZF{`U~0Az{A0W*+TulU#d|S)[emovq5~$pjt{RK)5Py|YEU@q|t'hR'&~4Ka8tnmS}VdsKKkucvJ.gv~$/1gi#}`[t5?q}yy2mbe,~'a;3Jp+{18>4cn17nw4~0g<e%eC7)Lr(p9R?|~8Y;f%7eVHzXV|W+~"
def low0 : List Nat := eval% b90List "~~~~~~~~~?FW|6(r?{T>05~~"
def wild1 : List Nat := eval% b90List "'C&FpHP(DjFb:Pb9f5b~({l[^(977%v/d6#hzq6~&_+P_qR;l;p7,#FIm`(~$?ObV01$Z8Wn8LZNT%x~?1(vAbN*T_Uc9'y{.U~'@&4FP<T}AX5Af.dsz~NFQ38vQ`}6BB8Zh0|~&7d^9OkIs0QRTX1$h~2?u1I{P|Qh4(+4T*~Hu%cu?q,'74V0Nd~KVh>R>#>B{WRp[~H+=ELa*QlAso"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
