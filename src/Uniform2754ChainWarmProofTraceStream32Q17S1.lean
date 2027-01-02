import Uniform2754ChainWarmProofTraceStream32Q17S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "%6L3cJM`(C?i+mc&$wFsKc%^73gD~B*Py(Ew$B7Uqn|.K`4H#jv=r+GN~q]Qpqkjo%$PY=FV2bY>X(O[}DE~PXy:_fWOz0CTRi(,f+FH=kWSg~0SGCEcY#{=%Xq*:V'2-g4X@x~%Qv`bc:{JKSkG4d67poW2/d~@<fFKDm]=j0Acn6<=>1?(~%hxp1X|r`Tf(}/q70P>A~4gPi}]shI|A>EMfk8Z~x7}qnWA.iYa6^,02~~~~~~~~"
def low1 : List Nat := eval% b90List "(Ro0yD'Iju]<jS~)Y+^=);?D;4KiG~)A2:Uh+wU<X2xO~+G/c9h/YQLR|k'~+]v8M[VniB+cpo~)p:k.|_@ml72QF~'Hn(*QW)do&$9[~'7LpCH*6Wbz?+a~$hbj(L_86>',56~Qz<Te3FoYxcAX~~~~~~~~"
def wild2 : List Nat := eval% b90List "(&R2KN&,tf^<T2i]4v:S~&jxmq,aS>wcDlae1G9:0~$>y^L6&FtAJ&Y1X?ys`0~Ccb6pr=F^@l4._IpsS#~)FS@yG/YU2o=(m5`Kx|~q`}-^V^:8T5h'OX^0.~*=]%AimX?I%4AuoOtc~MV;L{R.y<1bG4A>ae~$n']n@(j&<J6jUB4A~'-`82xO]@@)G9Ba*~&{R]zMwEt|B{Fb$~<}dJeCZD9/Jwx~$Km#qcy^5R((~(R)q%0IJr3~2B#%I}NY~@I^'y[~Ep6g~67"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
