import Uniform2754ChainWarmProofTraceStream32Q11S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "=ef2?6mtJJzuT,5lT<{H=~&*M[W?IGJ+7?p.pX_#lrg~*rcj'@thgn<TI'F,Zfh;~&ESh`_6)wQP(@PwRf&Z~`YXQ/ap*T_$>9hen4~)r`Y,+IPsxa/+1m7~PbeeJigLSLZmav~~~~~"
def low5 : List Nat := eval% b90List "&CVwa^jsz{H{z&~&EodKAGJ$R2VSy~%PbuAH&gE`bcd;~$R2:MJ|VW2#<.+~shNd%M{b*g1J.~Fx+OWX5q}h1Cp~&A,PDr|$2j*|U~2G+&^/uzU:{~M606]bAN*~oE$'FFp~~"
def wild6 : List Nat := eval% b90List "'r*$nIE@+ll<J5~&vHBB}|Mt$(bt_~%UO{BjvBYler3V~$RJZWN$`<iqXI2~siJJ}_&+=P}hI~Fx/I7AQK&}0&V~&A,^$/FuvV=}}~2GlAy`iWW4g~Oq'Dgp27;~)`f/bV;Y~(Cjx,.R~(3Gx)"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
