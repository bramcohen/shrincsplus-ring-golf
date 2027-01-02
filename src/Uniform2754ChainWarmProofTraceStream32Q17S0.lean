import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,17,1,6049611941341120408428180,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~)$t??^[<{#dbz~9zD:Rp>3Y)DA~$FFnsxshNK%jE~$Fl87i}LtZ&U@~04_}/b5HaP}P~MPQxWxWT{S~yFMXx5Kc~tX_2@x"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "+<L:BdiDJbL;b+h}moZ;#K.EO(zv{~%xsobOz0m9l9M-VCUARv9N{{F?762~-{:xj$UsSI1Ip+n>dRce]}u842Zj~3$Dp@F[^synp<fJtBGF1E^sRY2{~0,sHH2[+?d{rTeP7EeYGP,FGY`~*1Li9h>Ny|Ks_iP@/jn]Z't5;~%oU0=[@Oz2^xgDD0I#&s(Z5X~pyoorEig1sG3<u=@Cv4Xgz~5&Vf2YsDGfTKOoy36O,Gh~&A/@Oh]W/,{oC0AQ4pwo~Ny$ghR@r,TQR.i_M{&~(*>Ym`=(.n}Z$V6?a~L@'X4fBP@Ov`xxU~%p'H6=8r4cM9,Q~~~~"
def low0 : List Nat := eval% b90List "~~~~~J'8ggI(u}B]/:~@mxzDZ[+9L9(T~:lQ[+-SA^Yy>3~;8W<inL6I{zbH~%UDqD?cRAe*(2~~~~~~~~"
def wild1 : List Nat := eval% b90List "<1ICTZ)UMa3&rE8?%XP(~JfBkQ]W41l7CZ,lM@>xj~?#gtL}mtEYq/2.b;0u'.~.YsueG#4`NR5N}+;hFT3~&/O3_Cu`vD1eaiCxKP%@~W1)X/)nXddY9.ujIHp?~)`IPxz#98hR06(Phs@6~WNM0s}h/XR*sC=hNe6~%{]ZA<^AtFJ8(g/j<b~+^_dj@Eo,5.*`N*1g~-@:}ftOf8WE@R[*T~_^=5aKY(OcJM'|~%y/oq5wT%E]RS~,t^C-#,og5%~;?ehh;Sek~L<;p,])~N<eFI~8/T"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
