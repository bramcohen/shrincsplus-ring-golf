import Uniform2754ChainWarmProofTraceStream64Q19S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "sgsl9V)=Oppq#3j]l`<}[dGO~/L$Ax645Jx#uFd}I9&l0M,1n~Ey'TSLp3E&A;+Y_Uv]m(2QU~<x<ZYx%)>@*zWlq8b`VoY`~,DHLBTyLvw%{GM[@/dBnQ~%83z#8q2|U(aPp1ObhWO~D}O2x:EZ(/NK[=&l5J~')&ZJ2oAqPEG<28+P~D^5+4+#qFr;`}4(~~~~~~~~~~~"
def low3 : List Nat := eval% b90List "=%W/;NPKo&`t`KC~;RvjELDIi0|AV6@~:nAA}aMkEG?35RO~90,]RH<e7r%V)bY~0]X_(fM]E`6pU<X~.#d6>ocSD6,r&Y<~(rxXc)Uo{eg6X(d~$Uq'BfrzEEKW<L2~&9_/94;q.Vjx<V~7tCEI[p0f}@c~~~~~~~~~~"
def wild4 : List Nat := eval% b90List "/mL1/CfhHm$=[?SN0y~&.eKmN+@^uDS<8@zvU~4^wy?V=<QX?ijH>)`~qpCC?3ttM@eG8H<G~,i?{@#?Q(vbwmp<3~$Cieg:eDB{xp*q+&~495B&q&T{]qO};;~%8Zf,_$tes_n,*U~(lKXh[`G.9xE'C~(yr45;V4u0y]M~(S*lb?o6)d_O~QC7]vYJ2K(~&AhGT=:Y9~5?M`N;z~kHXn?~%MjV~(f~%~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
