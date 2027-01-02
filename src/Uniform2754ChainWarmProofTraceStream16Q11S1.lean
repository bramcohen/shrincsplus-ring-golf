import Uniform2754ChainWarmProofTraceStream16Q11S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "&Gddc2-QR'SHA$geB$O7+juUA%LZ~Qlwb+vR9m{6<V)=K`d[]mOo1'S)~$2V575C&J:Kw)QbRu%C}'m2%:5@~J.,5x4SW&4ax%C6zwC3_^:,0L~)ZjW&rU9yS}L`8+H)/,ggc/]~^?u4@x<yjX%rgtqtc}8,sp~&]0lNHSku3&u7uq^[0C.`~0OKLdWYYokr]wu7RI^j~D6k+Zp@?kDX[(vS]m~VkP$3Y$tiS4]3uV~~"
def low1 : List Nat := eval% b90List "~~~~~~~~'Q3lAOxsLS2]@~$:uLQN-Jm?L_T~~"
def wild2 : List Nat := eval% b90List "oNi)f@AVWknDz0U-3M~eDQj9{#:h5$/Hl_W]4~=z;whf//,LsDY?P#A#~*nM*o=8#r17ySSPyfG~$S?N>L9cJ3#4WARS6`~5]=<$2`#}TUG7{sa5~$g8B2q,3xFHx;@a?v~-2G.`([UT=ZKI1k{~J%Yim{`N#o)X?fN~{9Ni>Ke+Z?SdwV~u/1oiP:h&v][3~sG>[rEX*2$O"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
