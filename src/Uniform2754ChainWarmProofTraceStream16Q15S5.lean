import Uniform2754ChainWarmProofTraceStream16Q15S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "'w9yT,b,()4e[jcj[xVZ#{~_[Bm&KT(/oLh3Pf%n1.<,~$nSwSTi`4f,5w2B?8CbqK~$)J/txiR0}z}$>feS4D?~?S?dZTiX5}0v(3m*%T~'s@#}jQnyt(;@pN8X~X;i)?yD3mC8Ryrt~'6Z*s8CLf%l|MR~~~~~~~~"
def low5 : List Nat := eval% b90List "'oZT_GZj*i'B]:~'5Y<%&Ns]2F=M8~'oD+TD|IYcY:{2~&dx}cg}pP7R^Pk~%Xk)h]j')&D%oM~$0(3[{gfbC[viA~DI*bq7nW0`]Zv~Fj#p)(D5`m>'~%6=S9Cli0;&~+yUt|4J/g~~~~~~"
def wild6 : List Nat := eval% b90List "6:}6)c:2/m`4[*Z~&c,JIz'w@$QYw1c~7F;why=Pldu8K<~'+Nhf@#;Llt,1l~%[e6yF2V;ILoD@~$0ItE&Qt`L3cn&~DL/xAs#OQq#pM~F{Tb0.gD?'Gr~%yw(yU2,}?,~$i&ZjeLl's~$VPj(io$G~*?RE(^b~<JV]g~[Ls~s~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
