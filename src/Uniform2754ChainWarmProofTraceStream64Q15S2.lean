import Uniform2754ChainWarmProofTraceStream64Q15S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 15 1 84937601335907991607772120 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "&r;BN(_O$*x@Lz|51Mhpfud[:g~N(+<Vg3)F}dkU|m0It>[2:IFX~$=+geT8^doklWZ[H/1Sj$t,7v~fJi8/@`C`5JZN/kkEU&lJ+]~5g*H^[F]h[?F[_d[YBo8d2~&:.UCyvhSLI6J|_J=+C<(~E^`xXiA)1]|m4XE/'Y.~%xCCdnQOM5kDwoK1ga~3Q@a*rvpoiKnQ6r*~d;k=uMOzd6Ybk`~~~~~~"
def low2 : List Nat := eval% b90List "&)e35_0T3`/W1w;~&+eD;P6G%yYT9iQ~%CW.p-U+}VSQ)5^~$yG33XeNR6T-vNg~$|yeXd6*4Bp3_'y~$1UqWJ]02W.dr:z~kVTidX?>@ZGcV;~MOx#'4>%6L.fN_~-On786l05hYhik~*P3VD3kR^JYJm~~~~~~"
def wild3 : List Nat := eval% b90List "e+#8XjX]r1fGbS<-1h~:7#NQaB+wW`R+8=cLu~$t#M#6nlV_Mp9L]/Sm~1KZ,Uzi|wzUhx(,C_~%0cid<3_T2/N|M%6|~<EMOD0?(:Q|VJyu8~%ECR|bveV-b>g%M#~1=+Zt(wJ#dV&/Kn~cY/5x#2OzKZ+R|~$GrOK>jf;,q_LD~$:bx$9yeK=Y1m~)$&f>98HpIW~7Pd&hj95-~RPZLAsZ~f}cY4~NKa"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
