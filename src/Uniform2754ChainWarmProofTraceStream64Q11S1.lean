import Uniform2754ChainWarmProofTraceStream64Q11S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "C^@10d4hGHZEt7`ik<6hDcyp5=l~'&<$hsOw2)oosFgKO+PpW3k5jy_~*xDY<rv&Mg<u+}f&;Sgv}a=f{e~%yDr>VQJ|.8{)9kqDOIDL.wvP~R#THZJhtlWQT9m<ok?$<+yB~'fl@DA8@DrdKok(.?yM#sC~?sE?N=a07MP,W*|5B2lE~$7xb'FM0aBH9&I&42AK~&3aj+{lu+PL_0+K%]~(7^{?wN;d&c)[4X~~"
def low1 : List Nat := eval% b90List "~Z,pT^.pJ#kI0D~~~~qjq+S@p%zI86'~&[pcLIBkOeK2oB~1B&u{]%4hL0pR/~'k%vjEgsO{3wdM~cUrA_0]@}+LCG~~"
def wild2 : List Nat := eval% b90List "F$Kj.F`U5]=Z&NqMqL~5|{WJGz'+l7,3k^YU)~%zRTUsKLwdPx;+:?cQ~XWnSy}W=^QLk|+bF:~,j*TB(G:UKFD5vPZA~$?X+[LTOQMK`fJ_K`~.vq]PGdirs0TZi#<~c{0q`;^z`wvm@z7~%ez=4d,Av$ROJ{k~)ZWq=BC+s}t)Nl~(J6zx)aq0orv5~(4l?}uQCkzx"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
