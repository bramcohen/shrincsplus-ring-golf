import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,11,1,1202124279565404851607556,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "'SG;ewC/b9N}K@/fN]RBfai%5#cef~$=hgz}fpel4vo-5c?^>'E'}`/*hEY~&k(}|`{-%qCStoE]/8E5J}`X^Cz>~&WYfhP5_|)Jb^CeM9:T8#nQ=lyY~$eu(6uZ3<awdfd1>GtxOIkmYIE~Q]Mc{mu%63Z8^h:Rm|Qbj2Qm~,AboiTj(Y/F>S<}Uls'&nm=~$<nXq>?=$mk.JQ>fySx(lj~-u|$edE0Zrsn-)go#dt<~`d()VeURDKyCi<jLnH~%7Pu?_yq*F9|A(/;%~&?`M1hP(F&t{=KP"
def low0 : List Nat := eval% b90List "~~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "$|vBzE>'BEMibQUG)4I~&,k'I+`qdVt#O`NP8=h~%29a^6PYLBs|[FXru-c~t/#SBhr#C/s5{o?,Yd~8KUs8e3n0zIryicjIx~&vtUqvh9uW#,-Ecf+r~O`;q3Y7pG}1G37aZI~&q>{+'qsjrr.hR&cC~6F[.GOUeld8TQHC8~Z>Vsn^5kn?h(Zt{~cT4}%[5zc&c36)~ZNCgm_yLzdDr"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
