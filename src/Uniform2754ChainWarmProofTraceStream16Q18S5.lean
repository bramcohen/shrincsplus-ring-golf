import Uniform2754ChainWarmProofTraceStream16Q18S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "+w0$$R71m4rsQBB}XPh;9]~$</aCGV}Im4fyW((1k7,ig~&jT|Q`(eBI%;_c@kcQ=F{~%`?p|_KsRvVWCs{+%)>@~yrxM93|k*[v;-1Z9:L~6>/T{7pbUg`KlT+d|~&$S)2$_MYk/RGP_i~@5TNX1bz#&=1+>~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "Arc=&u?io^%uzD~Bz[=J;<K^(vdt*~6ahy'LJ4mDF1lo~5>Cr',aWIM,|^o~,?iD>YL:`6mn=r~*<sp]c@CG}mDSL~%A*V>pUT&`UhS}~&'kcc*uBlBrvK~:}]Gcge]PRu~$SWb:I?h1(~~~~~~~~~"
def wild6 : List Nat := eval% b90List "&Y*HAL/2*<#;1&k|~iK7R@O=Sovb3ja|~&M}q2MtK54KFruQ~=6U_noya|Ki^Qn~,{v3DDIEd6]nkY~*D:[EB0awf>-<D~%AiQgfd']WB5:{~&+li./uHEb}GJ~JK@MaNilSRY~GLPK2O|@v8~DrnR|ZD.g~%mp;5n02~3X>Ca/~onO;~%w{~,~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
