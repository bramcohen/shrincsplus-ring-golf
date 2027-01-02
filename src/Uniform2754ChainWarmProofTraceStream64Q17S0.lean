import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,17,1,187294221244038542761253051,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~&H%W)K{FI*BACC~lc<m0VCA9LLJE~0SqUKLK%gYhYI~$a]?Y=v]RnM&8~$@x)F`}4Gx.2;#~+qterWe8$_Ak7~$ETS9X6*,Sm;m[~)*xt1[_&A2g&}@~*<.&hcsM^[gG/v~$'JLzP=9%3`0BZ~&5g9^$eo7(J`~*7Gla;s#^k~/Dd[zGre~/2[[a:~(1Fu"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 17 1 187294221244038542761253051 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "'NuhNl{Y?HAde#^N5J7Z>O{o&0p,'~$1>MX?6G.n=G&7fBkT}Ez0>3k;of;~&$|qsE<SF141zv_wzrl&f%sh>[pf~%JEIN[cYdsV(N*lDg]&)BP7u,V.~$%LowZoCmAOzO0NR.>sE=^UhAn~=9)O:pU07=90/f#r&aI4VI')~(#ei3|aj`GrKZqxH[*boV+'~gphUbLsgJ@3trXln3L]n%~*jq60ZYCDq.@q+$9=Nvu~dRXj,7ZS+l7KYU_l<,~'Z.&2zSQGigPxm3&j~;G7Vennju+7x`a>~~~~~~"
def low0 : List Nat := eval% b90List "Dg9/ToU:J6pTl=~CjPz*FoopE_]?S~,cE7$ss6QK/52t~39bB>(kFV%|%OP~H@:DL3@dLHpB.@~&g;Sep2K$ZY2<b~<8J(:7M?ask%sM~$P,pi)Y+,$qSFw~&v^77WT1Y6I4D6~%YZmZw`vq<yb}J~~~~~~~~"
def wild1 : List Nat := eval% b90List "a|_t4*G_MFz(3<}C2E0;~y=r^6V3w<LrO9t/{eSOD~Wn^vO@'Tt,TI&f+S1ru(~6a$|pc4[`q,)T^#+[?p}~'E=8/}p9g6S4gT%^}rJd~c1vd4>INdHj?b]Rt?;j~)t01fmxn8bnstuZqwUX~Rm{2h^QRu9lH>]eKbX~%CTy68*L1KsDD)E)&U~)2%3d$n9lEvL2%}ch~)q:4/CC/POKqk&I:~Ml1]c&x#A$0[Y)~%6'/E)gN?MI9F~*leCRR@c+'/~88_XY?9vr~H6zl8l{~L%Q8p~8YL"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
