import Uniform2754ChainWarmProofTraceStream16Q17S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "/SsOo.8=OGBnEDYvw[/NkiV7=7]n~%&@s7Mxs7D%iI6D<mQt>eu7+dkSd~(>y,H|0/oBA:VCr86kj.<S#%&Bd~%}vQ7{]C7%jzk*JkBtcjv96JkJ~orW48yj<tpDpz6o]:E.@Bg9z~1)SrCv7MXhl3wsI5sxUhB_T~$WDWY,YNys/ic|b9}/Y@'5~0F=__2KKrc+e$1s_giNv~nMU{BiU#TX/=8+`hg)~&ZC^fe<fJ1^@7x:eI~~~~~~~~"
def low1 : List Nat := eval% b90List "$a'|{wB`lzsC<R~%$$7Cqjl}Dy)Bm~%(SDYWq4$?(8wg~&,.EqmstNh<MYE~&RM6Flf[[F'^sa~&46caU^UpV|?dS~'p^i:D4oV=5*x/~&/e0i0qm%iCk28~$_C}gZEOVvM<]$~<qfnn{X+oBgY$~~~~~~~~"
def wild2 : List Nat := eval% b90List "4Irb'V5r$[d_E|]vG)Uv~3@@%x7/6V9SV{zr#LxP}~)iBGb$53lF7nOKr[@hB/~$}f9br65d(Pb`40C][4o~G(Z/U^C*MI;Wr0U;L1]~'fgZoyF#TKr7[6=(x:H~K]cl/EoeS%s6`>=wA2~%VqL7DZYm;*kE&dCQO~,lrMQ6's=OIJ&B;iQ~9w{rz=*:T0O'Uzm`~8xeH1J^mn'y]K9?~$Q$?NFYz%{dfj|~*HDA2p#{Q;UN~?RYnN>6I,s~ogu_USMg~$W034fb~$n3zV~|E"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
