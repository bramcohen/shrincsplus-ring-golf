import Uniform2754ChainWarmProofTraceStream64Q14S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "1?5aFz8Ci&h#=d*E9k9st~$qfR'UbJmmdI&f^EF_t`X~(-ub,[1,m(2QJ6RU=K>O~%o@8kLeN{^%&0ijfGR@~h^V=E,q$35a`czI`d~.6fx;jcTRz)n0MvC~$0@gu95Yp'5jm<2~~~~~~~~"
def low5 : List Nat := eval% b90List "$l.uDbsflIZyMKu~$i]*$7X`ocbB+%u~$#UAvR=wUcxDyH`~l492G}jD+/j1`I~Ol9)N|J}V|nC$2~*J`&2F*+&H</(L~,G?drsRO-U{D-~ee/pRZu}oa4~&bj$bBu|Iu~0:DW'<Xi~~~~~"
def wild6 : List Nat := eval% b90List "%NP$s^A0jIht$P@~%(*0Zy$^p`SFkn,~$&7s6*=}JYZ5|%A~lAZp6n'pAbib(V~Old:HK>po.(bw,~*Ja7>ov$ERj*Zr~,GD9=uQOnS)?m~e{jsbz29--D~'^Kg<+y4Ym~%<62[aV]A~%$cL6My)~*h/BG4~7$h7~B4~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
