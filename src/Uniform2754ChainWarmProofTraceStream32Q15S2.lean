import Uniform2754ChainWarmProofTraceStream32Q15S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "1f;LO:i&4d|16d51y4n^ryU?{0~$p_&kddo'037VC8c4m.5F'5fw^~('-V.g+6daLfzlI9$s%epnh&?~%y2cZk9]PV74We(EDdC7J5L*~pIDRrkN.sE^9,vt.)r=J1^~0V><c;,Ki}6<ZCRtKP$iU~$]U5w>Fz>[ox95^|Wd?5~/jUKU'VoUSjQXwn&s%~mMIJ%-VKKd2`g{Xh~&Ds-N@xM.)7s8hf~~~~~~"
def low2 : List Nat := eval% b90List "*:6K$mb#<3X{kl~)YaHmDbKEs'W&)~(cZ_;ZicV}r%X#~*S.wvCe]_{cvl8~'nlx0S/%eCi1(Q~&z*fH(u+R>t^&X~%M7kV1$-G<o{jO~$IhjvhB-|CTfze~bXvZW`zA2QKJ)~,DkKKUiNjT,/+~~~~~~"
def wild3 : List Nat := eval% b90List "$kp^wF},3%An>K%}[)p~iD__/1+Ry6a(?>r+:'~)I[h=1^Egg2AkSf:gH~ZHZ]ZQw)ZV_4LTt`-~+JtCt)U|3g&J3UQue~$,^6]bOw6}x7>'EOW~,?iAj@*tU%|#'``}~Y;gys$q`R8E8#xH~%@3SOMc4hZ>=Q7a~(>wX4^5&(gQ,bZ~'z:%%EsL&(PgL~:ZXgI<b3'MS~t^??:P+PA~%*#8-.%u~%w{h1H~$uD="
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
