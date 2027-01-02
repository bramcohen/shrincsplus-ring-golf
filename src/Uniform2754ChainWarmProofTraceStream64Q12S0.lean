import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,12,1,42623992103307373963026511,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~%pytSblarj&.7~$BVQ}):ww91V"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "%s`unZ=Z?GOU;f>a@e1?Xz_6T0zBX~ZdgG8PH$:F7Bm[+6dKr)XT/zj<y]~$C#/|l{D:;aR@mv{ZeEv*%`;ZnS<~h=SnQAH(.0`U^qAO|xlXV]wzI8~6Xl0F)*h>t#u=`hv{xL:d81IL~&4BJU*tEq*HC$0^:D8/&vq4J~Dz:|xkcz@G8<:E:15I12:_~%ccTE2a)F)%B]tUF`ScWZ~2&zh2*:SVA'emJS9`1C~W#}%sGvZokN[I>x00~$F]}xY7elb%NK$V^~$}=Z>0@:YlqToU~"
def low0 : List Nat := eval% b90List "~~~~~~~~&$f^N]:y#IkV]T~$vddC>r'{;%>(~~~"
def wild1 : List Nat := eval% b90List ";o4$v4YTc?a>3HR|xDK~Dkc`h+;$AXrMIHA0{'i~8)`yQjd?#1>DqUKwFG@~*6&l>@TtS3v6Cu:^mOc~$aV#CBX%<LLPThj%2IL~;k{HQTl}=5&{d4+.RW~%[}27C{5Qu?g.KVp>/~5lG,[kxxBh^Ir'2.:~t7QJM^Cj5}m&9tU;~%>jzB1tUlO$|u)^l~%O1>c#<tTbp{lxS~'O<6]jZRlX[l;~&[h])fZ3g7o"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
