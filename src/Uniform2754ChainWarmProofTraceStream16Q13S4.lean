import Uniform2754ChainWarmProofTraceStream16Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "<V.'E,@i_$5#p4jV1.yoD&T~&:'k7ZM)t2[VdR(:pjK&FQ}~+k2{8J0VWiqXbcQfyK_'Dk~'S,$T(/qv6@&-;MiICvel~$-fej:k&GqeAr`^Kt|DH~1xQTAq}i|'|^)jy'SN~$M-@$Q)/S#l<DBc?V~,$v,0M7g/<a9S|I~G]-LR$/N;V(u<~~~~~"
def low4 : List Nat := eval% b90List "%&>iG6uyv}+{iE~%9}q*/UUhG+P=y~%:w/K@+Pw$vOM1~$EXfh5%5]`?]$@~$0d1LQC_.L3Mvr~[qs(u-J{0VR|&~:m{JiIbOr>T3m~),alMcL|iY%9y~&4X048ux(fR6~,^WW*+^V.{~~~~"
def wild5 : List Nat := eval% b90List ")oq,gkZkw,mrd,Kr~$Is3=h#Tql'`bF94~).>U{,.c]Df}$Xx~7:wbzk8Wu=OnMG~&>:<,p6],fk@z9~uq(Zw&b&{OwC$~=1'HhyKh6-TVv~)::epMgQac}gW~&i`<tEE35?Ve~$G7qA$t2Ir5~$6`3J|+yB^~&S[D9Sb3~)/G,%+~'m,^"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
