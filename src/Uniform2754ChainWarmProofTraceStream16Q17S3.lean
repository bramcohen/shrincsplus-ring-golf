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
def kept3 : List Nat := eval% b90List ".u1|c,AQLxSf#?rb9Grb[qf>}~$U.[nqzUWo;wAq@F`VV`BCg^O~'RL6u+=nk=SQPj{b[s%daI>>~&1(C_=,rCNw1r8Yx.nf,KY{~$,Ciw8Xy:(jfQgI,s{|q@e~9[iSr]1wL(V7O2=#cq?R~&=hjNVAz$$:?N8)?QzV~DSh:.Cp^8Gm#S9/tu~%eJNKJ4pmouI3L=H~2G%kW$R<?hBo+F~~~~~~~~"
def low3 : List Nat := eval% b90List "4U3HqwpCcM>kjT~441^Y}9{P&MBO7~3ek;6uOQ:g_0Oq~4Ia5*l@WX<P4Ac~+XRu5CEWLsvP%y~,TxTN*u5{EoHw/~'`Sw9BF)X(rLov~%xgq.8v9`%0b)s~$1ow`zG@KULZ%[~vm#p>2t3d+ff~~~~~~~~"
def wild4 : List Nat := eval% b90List "CDmio:&At*E6yX=6%X~+Z5RK[EtWqMm=QLVvs~SY/z)6|Ybv:wJ8V8c~%fQ`Ki*9&}LEb_U`<~DLnY3i*MAKAK[s)_~'7UFilkhpV{`1V+Z~G1t5vO<up7LV7cF~%?0FO@@pN^e2CL+~,k|a7qlYyxo8XN~84M@3piZ*,r22~6DL1P#PdXl6G~$A`L;4#B{y^~)[NZ}MUlE~<oyJ|T`~i,{n5~$Ku=~$d~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
