import Uniform2754ChainWarmProofTraceStream16Q14S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "'F/9#EX7F'zX|XS>T<g#zk.z<~W0MTZboWG<(oR|b6aVl#/Pv4~$Z$EirYyJgD%j+'/2<7R+h#c~xjK%G?gqZq>o=YK{=aV:#W~;4F]7zhHQFs'iJOY),W$#~'5[?],ZIOk0hPXM_f'^$~O;+@(,-M+r:YmP-wAo~&_FK*{=cD??WQ,WK`~6es+lE`3Z)`|^Cp~m7bWYOQhHfs0y~~~~~"
def low3 : List Nat := eval% b90List "%^F$bk>By8(@rX~%l?#f2{q$](tv7~%D#n#4A020g_^&~%Zey<a@bkM%izs~$TU5<WTuzGo<[<~$CZ9zk.B{XLoK;~{l9fE;U]<UZ=%~Ec21ixV:Z0bJ'~,-5P9*eJ&47qA~'4N5BonlrhJt~~~~~"
def wild4 : List Nat := eval% b90List "$4:lVKk(j%J$tgI5+^~?6@#J=KaL8AETIOtH~$`M-0v(XJV*WC/f$g~+>mimQ$?g8w`$aD#~$-eWKPno]*&;3l^l~0.faDq,c73EwA(?~$891/_K*Ey1kw'4~*Q*._{o5DXng[4~GK{)'$u5dQo%4~eMZ0+PYad+y.~]|DWn7jqa2q~%NA<x@)0,+~)Hpx}BtR~-%%#;X~*/Zq"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
