import Uniform2754ChainWarmProofTraceStream16Q19S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "3sptJ2|*`j`wNPHjswDD}_gX2~%DXBr2Djk:GTcU&):YspN]0=F~*0]U)WAnnXkfz'kdr.Z%t1Ou~(Q6WV)p^tlGHHm65dt)e5Y&~%43IAd`.EPv;T:C4b}QAL(~Tk$6^e&R2vKgoXbq`sDb~+XMGt1?:7Yh>L%r@;2K~$.fFsqn@Xf*pUWb8NU~,yn}m`yH`KlP&mAy~cO10#R3E;2086Z~~~~~~~~~~"
def low3 : List Nat := eval% b90List "kUD=gGo`[40cV}~l3)[?:j0z+x|p(~XcVMp+bZGY5G71~TS(R%m}Sha21VF~Pcf%0smOj;DXFQ~Fpm)4MOJu1d.cC~5.lGdXN|mKMI#Y~2BdzsS#W1/<_T?~'J|#7_W;ICO1(+~'AxMMNEN&c.__~~~~~~~~~~"
def wild4 : List Nat := eval% b90List "$oNeTnewmT'XmXO,2>6~R%Mk5#5ftT'd@*n<XW~%y(|r_4jr[c_a&>%if~3I4/t(wtjBSv.PDW}~%&VUOk<T@?'RDsd{o~;V6NA(Qd8X/LDc3f~%6@v_'x(]3[yq^be~0r'uu^XvJ#@:?SX~Xp%FP{$51>u<x,~$;^Uh)sx_9jc,X~$3Oaby:XFzt'n~,^yZ[dNp@X@~d>'r1o[Vr~&c<{p.[g~3*N`u*~S4fB~$8I~&~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
