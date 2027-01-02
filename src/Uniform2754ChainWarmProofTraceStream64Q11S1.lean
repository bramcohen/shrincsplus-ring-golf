import Uniform2754ChainWarmProofTraceStream64Q11S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "C^@10d4hGHZEt7`ik<6hDcyp5=l~'&<$hsOw2)oosFgKO+PpW3k5jy_~*xDY<rv&Mg<u+}f&;Sgv}a=f{e~%yDr>VQJ|.8{)9kqDOIDL.wvP~R#THZJhtlWQT9m<ok?$<+yB~'fl@DA8@DrdKok(.?yM#sC~?sE?N=a07MP,W*|5B2lE~$7xb'FM0aBH9&I&42AK~&3aj+{lu+PL_0+K%]~(7^{?wN;d&c)[4X~~"
private def l1 : List Nat := eval% b90List "~Z,pT^.pJ#kI0D~~~~qjq+S@p%zI86'~&[pcLIBkOeK2oB~1B&u{]%4hL0pR/~'k%vjEgsO{3wdM~cUrA_0]@}+LCG~~"
private def z2 : List Nat := eval% b90List "F$Kj.F`U5]=Z&NqMqL~5|{WJGz'+l7,3k^YU)~%zRTUsKLwdPx;+:?cQ~XWnSy}W=^QLk|+bF:~,j*TB(G:UKFD5vPZA~$?X+[LTOQMK`fJ_K`~.vq]PGdirs0TZi#<~c{0q`;^z`wvm@z7~%ez=4d,Av$ROJ{k~)ZWq=BC+s}t)Nl~(J6zx)aq0orv5~(4l?}uQCkzx"
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
