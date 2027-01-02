import Uniform2754ChainWarmProofTraceStream64Q12S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 12 1 42623992103307373963026511 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List ">yc,1Jv|4[e2;FEWaTVV`gz<xf:~&_wLq}%e2S9eh#tn>U7(Hl_}9=]~*VeZd'^c:BN$RcQjf(msZAmF6[~&.M0GotJ0F`iUf/vCZFMdt?=t~ZoLFyphEWk%<o|]Z'Dt)%.|~)[-16O&jcww$$uin*StxAy~QCB0x6opR7bm$F0q13}/~%LlQ^=(Q@RM%>dg?%Z*~+1@lE{f(9<R{C=u3T~52br]K;JxCB-:lW~~~"
def low1 : List Nat := eval% b90List "$kk4++244]90<z~$.,k8)DYjMyH/#~f3YAR=16:_c:b~$K{x1v7m#@=vpF~'Gp$L2hDxepYvU~.)l6#b+N<(XT]3~86oj,U$LI{>x%v~-50>Q}?S9@qJh>~'$MiJ)(Y-Il'42~LbM@eoJ`_o(qs~~~"
def wild2 : List Nat := eval% b90List "$fwy90J}[EtXi1_@z>J~wJu_py*nRSLq{%?6J8~0|T)*^Yv/dT/uS@zsa~%mR>z]{vlp$|4O;x+s~R550aAXA[$iZ3JC`t~)@Rf,k*jExU9Kt+1M~XD2MiD*5d$dGhRqC~&Ke}]BoXk%.Rk'lw~0=%2#.>ZE@qVt3L~A,COr?jl1strar~>d60Wk^bbR*|6~X]@(yFpAf/|~QKA{Q@Lrk"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
