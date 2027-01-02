import Uniform2754ChainWarmProofTraceStream32Q15S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List "7O3L|m&JA9&cf8Aa7Oc(;^Y}K#~%Kv2c_Zp{UrSHf}m8]DHkp8MiI~)Y4UcXZfP`T@2eV$owFv=IvMN~&m)'xC,AIj,,nbUO4]z1U{k;~$*]fg&GqqnXsS.*(yVEcl[2~4{1^D'px'1D&OHmZ5bi|m~%%J7tcAAGLI7A$tIaW$^~3LjVpHnTfJ/xd+tHH`~{s)NC1]*Tp0v2ZgI~&yF<=BnoT@Eflga~~~~~~"
def low2 : List Nat := eval% b90List "+FxoYtL.yT$093~*^#rF{dar=0C^.~)Y?|3JmXmjSivO~+dJXzidRw>UjG^~(X5aU'}@;fd?M)~'W3tFds;F.#}E?~%q.Mcc3]GI{d(2~$_9C@mAJ}a3%]N~lWdMlsf$.EG6&~.e0m<(VFh5s,_~~~~~~"
def wild3 : List Nat := eval% b90List "%5d(_X6%'D5d1RTslXK~xsp}}msjTwDxPj*S[4~*itoVE7vre5*tChMRt~g;`zp6xKpB%RKb{+3~.+TR}FY#E/#dCK=qZ~$@nhE_PmkWUOGLeMx~/$kfs<2PF||vs>,X~dMGM;jn90?[I0ii~%dsp%PpP[C>tCwB~)0Po}n48O_+Oxd~(`Zqz*ctRO>Uq~>HM9iCKo]*r~}4l<8b*Os~%9{9LU5Q~&,&ZP<~${9X"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
