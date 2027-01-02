import Uniform2754ChainWarmProofTraceStream16Q16S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "*PY3+-Q_8)2/[n@504Kf@z^us3x.~$=lgkIV'ajH^$gu@aolF]jW|s<)?~&AhH`IZ(iOqDl=se7:haD>9F_ka~$l@6<JTQu?jn#TOA4L-KS&#vT1~N$y?7=WovZ[>mUoDJBwo7wDE~*&i4IA4Or:e4'z{pfaXP>19~k+_-)s^@9AIG{Lu#j12Y.~(j?GT*6u*:Ms-S{5/@HR~B[t+LfNe'zvc&0^:z#~$G_y`()0|7VO-t$#D~~~~~~~"
def low1 : List Nat := eval% b90List "m^1NwXUXg5iUk~i/w5p$8L28ROA~}(%3&U5p?oU3X~$0(l+`1oy,L#8_~$#hnGd{31`,e`r~$95xz_IA]:Z(GV~$P<d?e{L7}ib7[~$MG+2nsaiYKkIe~medX;JyP}^PU0~:yb[yXx3AW^=v~~~~~~~"
def wild2 : List Nat := eval% b90List "(Q,nx3%wmRQvU/.F]v.b~(,XI=tPk1W}kCp:iWVq8~%8pkx'b'o@Zp|W5So,]D~_MaDnhkW4vx+:'mc+nr~.eEP_2VC-r;%7*&w_.E~$WVqj{i}F'EcX+p<|u$~0FT3[9AfGx%[+sxc2,~r2s*[Q?#Nv$sa-oQ<~&B<T>?(Sj|OO,^gfJ~*U+.M`]'In)g&[22~*9d/@N8hUr.xFOv~KvU[`p&K]SUw{~$vN/R9iu-CbW~(po{,QyQ4<~/9V+KgmF~2eCq5<~,A}x"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
