import Uniform2754ChainWarmProofTraceStream16Q13S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "'R)uMm7A04B/tW.C^9?Oh?;vI~WZ4]*%w5q)|[KLS(Efu+Qb&g~$U{^58CKr`{R{YZ'NB|dy@5+~ob@l1x`*_qF2d5Z>iPZn57~7@NB|6h2DcEiq:0{(#$;|~&#h$}]XcXh,#7XT_AFw4~?_BJ@QC1%8lK=Vj.gI~$|oIEx[{1ur)&t@i0~,$:d|^SyG>xB7'5~:G|_sw#JTt5=6~~~~"
def low3 : List Nat := eval% b90List "%<+6}*++:VZ]Fz~%B1+z'VV.)nc.,~%DNo$&7wQ6efY$~$J,,3^co_NdptP~$+T7gb<Wgd47C:~$2aJ[eo%[;){Ya~ei,0tbmYbf)7]~H*TCzUYr`EP=7~&/CCG0N.;w{EO~$O}ZdWwXw'G>~~~~"
def wild4 : List Nat := eval% b90List "Gc.4oh85B@+*gh(|k~,9sYLP1S%M.Rz%)>L~Sy`Pyb<mD__q9o0f~%Z.dAZg?)R+{G:Lv~CE5|Z$ui}7&qKLR~'+nUP{{RI;P$<?a~Fb>LQeaJRaW|y4~%Y?}>>Fis]zBOh~/KD9;k,Gy%x50~7sd=%p(NUPLa~5+_NNN(S#6B~TbvT`zn=O~wh}W0'e~dZu#e"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
