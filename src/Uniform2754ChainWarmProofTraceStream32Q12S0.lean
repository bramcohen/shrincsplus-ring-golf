import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,12,1,1311519765398628909436819,Cube32B1.data,Cube16B7.data⟩
private def w0 := s.state 0
private def z0 : List Nat := eval% b90List "~~~~~~~~~~~~"
private def d0 := cache (s.old 0) s.q z0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 0 []
private def c0 := Proposal.retrieve cached0Grid
def w1 := nextW s 0 w0 c0
private def k0 : List Nat := eval% b90List ")|?1s&_.8ZaiZ+Dt)elhsoaBYPYh3~%*uaG|;>YN(gOMUFo3JJ.lzE;aiW(~)AF=z3kTywL/sq#UiH^ZTL]leCFE~)O*1Xp@dO+$h<rM/K|Y(]pcwIm9~&MH`PwXNkTVgC3DN1*(*5DP@R=~$2z%^#RJ*X(.;$Knwb^6ZL:T.~;|'Z|%spEaw`'a5sz;N=px/~&vPn%et48^YZo9eL21<Py=~LTbK'MkZ'v]`@C7kj?SL~&?#I0>cIJ}9]v*n4;Bk~3}aht^^FuT4`bIeK(~RX3^A2F@}A&]N@;~bnkuU6}EDjNk["
private def l0 : List Nat := eval% b90List "~~~~~~~~~~~~"
private def z1 : List Nat := eval% b90List "0x,<A$5_+f3lEH{N){3~8>=69r341WReSeB/t,7~26`3MOVBS#$SUTTaCfq~(p_y4^d2hSJ9'HJIQ$V~$Vkgn>tUTYnQjVS?BHv~=[yu.]ivYrEm3?|;MN~&:Wv_O_=Hd#Uzg8<M`~=+]z)f?n3K^`[2m47~$H6%W'#a<dPN[pm#{~&|bf`VWI/L,mgP)h~'V)+Tyl>0LY3[b^~*b,(c*f2o/AIz~(lHR.[m&a(v"
def d1 := nextD s 0 w0 c0 d0 k0 l0 z1
theorem fineAt0 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w0) s.q) = k0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 := mkH s 0 w0 c0 d0 k0 l0 z1 h0 fineAt0
