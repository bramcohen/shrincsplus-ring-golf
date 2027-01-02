import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,13,1,1550109641706555465193274,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~/$CO1JLJ(Pdu"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "*k8m'L74P5T[5ar(e>PFzV?<m1VRV~%J,`yuREqV$IbfDl5/SHw5&Z^W`my~*bZStpG,PDcYt}@W`2+VoZ5Ky0$O~+TobpQb|'V+sv32FcQ%oq2V'aR3~('7qH772B7P4:pHBwb/e%k3Ho6~$up$eAE;;2@C]u^`5cN@Ng4`J~PbhL[ark_g53d8(_??>qfc)~+P}y)zZD;o)0$lnb`F./C]~$4Yx5`xhO2/yt]8k^DaAY~.g]F`Om0dK5S':u0v{F~jDpXXVSc3qfmu`.#D~&Gw|/8Ypz^fiKf_R~,%sq+f[;^xw(9+~"
def low0 : List Nat := eval% b90List "~~~~~~~~~&I&wXd{Cz>qiW~~~~"
def wild1 : List Nat := eval% b90List "W*(?,=sG#D6OOYw>3%P~uA4o^VY6f*g5)1r:a7=~]DC@G;jfj:GnRN&H^b=~;:^)g,9=n]r$;Szj8DZ~):pz:'70tc^kGm[&FG|~$1>p:bC&'vu<muKAq&K~1$I^8arI[AVOMK8$Ah~$/]XgmVn_tw_U;aW<N~(_O|p5?v}UH'l1UFm~4*rW2msa8(r+Jvx:~6TMz?'@3^G;6bz:~RBNWDoRuO(2gW~j7%3tzo%*0U~Rm^g/jRD("
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
