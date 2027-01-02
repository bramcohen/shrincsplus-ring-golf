import Uniform2754ChainWarmProofTraceStream32Q12S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "'4:HOel0n[Q1Y46#%O/Zn=d~QP%?.:NE@|IMZg-pFUO7BD~$CXzNW,t%K9IZzfU,wBQ#X~^#1g<`wwL1JQxMDug2rm~/w5ON?U]4{1y^>m&$4Q~$cLKj|txt298bUEM3F~049X{@%n[=H,G*[v~i4]F_Z|:8o(9Z&~~~~~"
def low4 : List Nat := eval% b90List "%u,uB{Q>=*dTFC~%oyCJ|J/>:EXoi~%>`)|<vECeF9`#~%#+9?:[Jb+9>0F~$K*I<t&Bqe2Usu~}=L4cO0q@tr^E~?x*XO$ZdUE<)l~(Q;'l#/]e4`[B~7+##k8M_oTX~SxSrZm_%&~~~"
def wild5 : List Nat := eval% b90List "Al.yK2O47A:4kE@~)<;Ri'wPo}b)KeY~?:2A#3[4@<?)cB~%q_<WvX#Zpji1F~$SueZ{v2:Aw_f$~$#ItZKa{'K'0uK~@&]wj:%GR;RSH~(QsZl;{JM)V4=~9Ky@4BV6E+Z~(n_;TQY%hd~'x]FU:od#~,^qtn6'~+JBkG"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
