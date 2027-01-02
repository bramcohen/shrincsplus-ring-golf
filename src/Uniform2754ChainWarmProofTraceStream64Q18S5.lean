import Uniform2754ChainWarmProofTraceStream64Q18S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "NBV]u]W2:]8BaGRv-WSPY~)5Ln+f8.Jdpt;z/kWhxm#~5A7Vd5#2.yz1A[1pus5_~/vTu-j47[u%VK(tE61q~'YcZiSo%#iZzI,sss|~$&$>U$69+%GGb@DYE~0U})A)O5Q)13uB,~~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "+$$[shRFG$M+481~*LL1di;ffWiTSu6~+9CgvDvSy9seXfq~'Iq^VAmvF/eF`64~&'A8O)pm7+h3l5c~x'R8r-S^[{jP-N~$I7Pr^rynoQS|=~1eqjZy##*t1W~$<a8%$bow$0~*HTA]E=(2~~~~~~~~~"
def wild6 : List Nat := eval% b90List "B/#6&/`W^ZrJd^Y~0<t`/+sn/&)<Qf8~+]].4m[2EOTM;Jf~'KGjFVD3:{aQPRZ~&'H,}7]#.=IDfwz~x(#P)K6/<s(4I.~$I:y,K%wf}+(:1~1yD;zm/z:Ks3~%-V(p5p)w?W~$zY-IKz$]Q~$n-0mGj:1~0_`Z.Sc~tD5,K~'*:V~17~%~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
