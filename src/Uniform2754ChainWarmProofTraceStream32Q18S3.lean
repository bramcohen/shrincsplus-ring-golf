import Uniform2754ChainWarmProofTraceStream32Q18S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 18 1 9900206370836513681627255 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "%tiT5e5rR0/F0@Ygo5xTCS'El~H|1d@}WuJXQ@km.U);.kKnhE~$7KsEj&3:Y[g*UEq`,Hs&6{w~r)_=6RQ8h)T>R)+G)@.#c8~?m@ju&q@3Y&yo>>$fgrw+~)@L'CJAWVnSb1R{s_Bf[~}zrlcok&mlOLPFwMq[~.Cd*#Ue2n}?)B)7?B~vK]tQWnQ&WXJodv~'y%9Le,U`h+b@j~~~~~~~~~"
def low3 : List Nat := eval% b90List "IzPbZE?@T.W9:^~N58E_:{ZwUihzM~Kp4xa&Q<j`ZsWB~Bn`O5ds?|(k6;h~?<d}y0fXp.C0N%~6o$:x'*:F1`dl4~2j'56<O(FWn0Gm~(ox#Ky&LG5qc2r~$'NrdWITyQ80+N~IrDP^XAb'L_u~~~~~~~~~"
def wild4 : List Nat := eval% b90List "5#zOPf[VIfG*XNOT_d~'_}DX28<@Q8hU?|'py~=f:dP_j`^HCt[Ng3@~$KE/y,*fw8&;}X^h;~4k>/#cN]<V|LYpgs~%4%xvWjHxO3yu#)2~6>>$/plL?XOyST.~$9B=lX{Ci},un])~(RJd^[7Q'ZxH3<~.I%6f25A]}l9K~,Wo*cn^B3vg2~k<3t=SJLAs~'TU{I&F6|~8AIKDUE~j;1%F~$yhs~&I~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
