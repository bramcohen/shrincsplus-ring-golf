import Uniform2754ChainWarmProofTraceStream64Q14S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "%H}W6_`R]tB^2_sp5emfwcY~?w3:Tpbyo/j2*D]Y(m_=^@~ph&LlRna$wH%vIfMXx'em~M?m#nSp]53Id8k3#MGIb~.x)]K|]Fc+|r@>r?il*~$hZAGa11Pq3lEqD'R'~4wIg_m5fXJIDHQ6]~$7|tjuF'e[KuS4P~~~~~~~"
def low4 : List Nat := eval% b90List "%&,w9p^&YKl<o^$~%BkhEOR<EeH?$$3~%7i]fjDKokB*_jj~$6rZu``@cu)Hs&r~z*ZH{TB}sc:{_s~T|fM'Y+AG/TVJr~+kiw.SgD/DLPqY~,p3T,'KL^z1;U~TdQDILO5Rc6~$vfB`]wi7;~~~~~"
def wild5 : List Nat := eval% b90List "%'.)L*f5BNVF;(JR~L#ejBq6/e<,'yrV~'$c9;{Wt{yC^eIP~$<4W1L;0UjxS0W]~z]eN=]L6]EZOxU~U'w32>kFBW;RkP~+lC0I3I@ypE[y@~,sO(@2s/w}:ju~b<^8wP0n;tk~Ak'En*V49E~>++2lJ>t>~$,#mTsbM~%j>k9=~'8Lb~%z"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
