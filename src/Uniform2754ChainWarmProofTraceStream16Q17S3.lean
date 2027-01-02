import Uniform2754ChainWarmProofTraceStream16Q17S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "+A=x%A4Je=P_{<i8[IR-182G6~$3ma3DO*AS9hb_$o%=GKv;FGG~&Og'OU.j>e}6INC3u{-}CDL-~%LNq#P3po}E5A?AckJ]6jcs~r_H{l1F6FH[Shaw6aTkE7~4O,NkevuouW:^,*AlO,d~%b-AiP#_W9lx7n:E/x+~>5va;=34fydFSv,.C~%>@H8oJK1oQ&,<-@~/K<wrEtQC7FdkH~~~~~~~~"
def low3 : List Nat := eval% b90List "1??lYMPEI?6IF5~0}Jv_4Lqd^q7>h~0Y0#C5/qUe|v-*~15:w/4Zs7[ps9M~*IXP7=u+jbJ1X0~+:<}(*5pyu*z81~'&Fdl;>we+|M3x~%SuYh,Y6fZrI<2~}xCMNxk.Yvzc=~lB<M.W[VYAa<~~~~~~~~"
def wild4 : List Nat := eval% b90List "<xjcL2Cu).$|.>gmwo~*-i(%'yCxbfN;BjAHK~JlM$X84L&a|PYa1.b~%<xBHDs6FnuVF+^x}~>KPo#`2eZIQ4-V]t~&V2Rq*TyXofvH4kB~A(rh;'n(YKhG3X0~${GL;fm1h.?;%9P~+MV4MPt)2c|X^+~4^bdhmOq=PbxQ~38_V)7pC04u|~$4?Cr$%Vx&>~)(.iDm++{~:7mX(_'~e/03}~$G'm~$b~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
