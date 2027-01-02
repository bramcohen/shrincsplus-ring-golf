import Uniform2754ChainWarmProofTraceStream16Q15S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "+q7'_EkV:9i^}wVr<<lV^L6KkgGG~$P=g#Y`0JCHPLp%&v>;pZ4t&dQUO~&eYFB[uSdLs+mj_dIGOJ2ee]}5X~$r;EcrKBFrO:KtXwbzibB^(tl]~LOCo;TJ=0I'v1y{+8#@0CtH^~)&%kMn6<YMJ+h.ASH7pO5`X~ZB/4ZJu$`gUNLz}dAcl*&~&xuawI1|gP[2:d|=c|:0~6ki>dWPxS`WO,+;>nx~er/[*K$zSAVQ6O&o~~~~~~"
def low1 : List Nat := eval% b90List "6YyS|=14Afxm(~7`}F3wUE^5)$e~D0IkKpdhw8nv@~WoD_Rik>{Om@|~@Q)asuV@@?1|x~fc)Cqd|Q>nTCS~PdmV/XA19r71+~xgJ8r4`9OFxel~Pfq:tEi=;5WBy~0{QIUVD<O:tff~~~~~~"
def wild2 : List Nat := eval% b90List "%Xe/)<$h0Vh6cJ(]5#M(~%F+p$JlgF1Sr9U/jw9`u~$&Q:5,TmOW)>VI6E:f]]~?6iEB#/6;C&%DDuWBxe~(D6FZYo1G+4/:p68yqy~eK1j42%i2/qY::]*XV~)'Z^A?+Tq3G$l|1A>+~Fv6)p;pyqP%TwrbMm~$OyKL`7T`@olcp:)^~&A7{|@LM<J>$IU?z~&0K3[.TK%cy,$;a~2RyG2B:`Xu,/p~T4x{tgNc.NY~$7U<+()%a)~$`r9TPJg~$'t<i;"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
