import Uniform2754ChainWarmProofTraceStream32Q14S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "/AAW$A:=d.HuLzU>@JtZV}Y&[k~$PN1R)k}@bW.jHWbU(INx.:=|6~'$:8kf>ube<o((|4A2,(rbiCN~%3w3(((}2w)*5C$1MbKIgKkg~WB;dwx(90CDR)t?UXPNdnA~+Nh;I03)}.)`'y+UYUf$<~w@]?&n+$`7^MD(>*P2E~)J1eO5:21KYdhEoMiw~CK'+M5px;%4Wevjr~$<{woU-U(TslYf@~~~~~"
def low2 : List Nat := eval% b90List "(gFbQT*q<#%q$]~)?PZa,A':8Ns$=~(z))|q:QRu5HxP~&P,KxzJA$Jgflq~&9&mc]ox[I0ctR~&0-8g2+hp+kZLW~%*wm<FRj9'McIa~$8)a:fB_49p,Nl~FXfQs`.cf(8E2~%}WBvi`.RJ=V&~~~~~"
def wild3 : List Nat := eval% b90List "Xo9Vr|cw*fFEWlUH1F~9y(W,TBw(75e5P6o0M~%+{c7n6[%_J@E:ZTkI~4t9DW#+Om0b}$tp[J~%e3fg(@n[5i8'FZ'j~C0u%.{e.9qvmg%XH~&#X09$8$au'3RPHN~4Pn/1YGc`2s'$wa~gUswz?N&HM:G%G~$c_fo>s<z#FU}5~$WZ'):mi3YOin~)*?bbk]Q8I[~2a$f2gYzg~;Ed.(l=~4?$R,"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
