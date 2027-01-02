import Uniform2754ChainWarmProofTraceStream64Q14S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "%H}W6_`R]tB^2_sp5emfwcY~?w3:Tpbyo/j2*D]Y(m_=^@~ph&LlRna$wH%vIfMXx'em~M?m#nSp]53Id8k3#MGIb~.x)]K|]Fc+|r@>r?il*~$hZAGa11Pq3lEqD'R'~4wIg_m5fXJIDHQ6]~$7|tjuF'e[KuS4P~~~~~~~"
private def l4 : List Nat := eval% b90List "%&,w9p^&YKl<o^$~%BkhEOR<EeH?$$3~%7i]fjDKokB*_jj~$6rZu``@cu)Hs&r~z*ZH{TB}sc:{_s~T|fM'Y+AG/TVJr~+kiw.SgD/DLPqY~,p3T,'KL^z1;U~TdQDILO5Rc6~$vfB`]wi7;~~~~~"
private def z5 : List Nat := eval% b90List "%'.)L*f5BNVF;(JR~L#ejBq6/e<,'yrV~'$c9;{Wt{yC^eIP~$<4W1L;0UjxS0W]~z]eN=]L6]EZOxU~U'w32>kFBW;RkP~+lC0I3I@ypE[y@~,sO(@2s/w}:ju~b<^8wP0n;tk~Ak'En*V49E~>++2lJ>t>~$,#mTsbM~%j>k9=~'8Lb~%z"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "5tsJNGA06Nv.(+:<]@j.K~%AHX8W_,9%{w7jSrIXtwd~)AX$9.W#KB+)9*Il]AwZ~&MfH7iqN55ynZDuq8B>~w*wia,._7yGsJ7izs~1;duj`nW[+Q1uR{]~$BO.Xa(3L**9cyD~~~~~~~~"
private def l5 : List Nat := eval% b90List "%,NY}SgR]Wgx];5~%)XRHzL+Clos&,]~$3dj{.:QX/7W^_7~xNP2c_qqXkI6}:~Wllp[/q}_c7y|M~+Yh(3{rJ#<=knB~.g}yV+o:B:jaM~nOuJMb||a=8~'*tTPJJIRm~2B.ZS`+(~~~~~"
def wild6 : List Nat := eval% b90List "%uK5x+}W9s0YOLi~%H$4ADe6x8<6%Cf~$6loG%:uzWJ1<&z~x^k:h_$<Y3K^9c~WmBUGH@m>P'KP(~+YiG|P^gKiMi=j~.h($*bt^HgRAv~niy%aA1q0K(~(0WV>^d6yp~%Ouk?Kx`U~%4?)<b3v~+6'3{w~8cN8~CT~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream64Q14
