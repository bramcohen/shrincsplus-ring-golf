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
def kept5 : List Nat := eval% b90List "7Vi@tA+:TBn]'5DC>H%U0~%L{;NizX}0]6qHgSi4(z[~)D'92CBVuQeVftWBNCY@~%hT&gS.{q7EX4WdpTvy~Tp'_'/J3mABZTe&=S~(m+b9;<C$E2JOO[i~I^YA`}n)SSZ1qX~~~~~"
def low5 : List Nat := eval% b90List "%u,`y7jFZrA5SF~%w+.1Oh&,O>NOK~%1g_UZBzK%?z,?~$?5%MQ_E09Z=6|~hrlmd4EP)q,+v~ATQX2i/80,$};~%uqNc*LkoXSHn~/rRaunL5)eS~Ha9E<.T@)~iTD?x[:~~"
def wild6 : List Nat := eval% b90List "'5f;@&.9#sV4?8~&Eb-^KeKQ#iJyL~%5yAE)Ks|-Vz$Y~$?JVE+.mIe(d<4~hs^X9,)%+W#Vn~ATT5s#nh@1fDo~%uqZ/-Q{{Wm;3~/s2VGrdg+>n~K,H,T>p(I~)27{]Mo5~(#s3A#(~'y7HI"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
