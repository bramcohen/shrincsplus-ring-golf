import Uniform2754ChainWarmProofTraceStream64Q14S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "Hcv0c6ZtB7j]a;@ad[E*cf{MU`v~(4|D)1L/1UZQk%Oi&b:+AWERc:o~.Ouepu&L65EaLJ5`he`xZjt@$<~(WQlZzhF/hL0Ebi^%k@8rOi[2~$AW4p1C^iE-l>%$+h)lmWQTG~4gz$zAq4WOJ3=*V2#NHJNn~$hyuM)xIwH:OiknAq_:-s~.6r%F,5OZrNDu>TzJ>B~VmklguEk/=HOklT]x~$tomSWnG#G`MyJF7~~~~~"
def low1 : List Nat := eval% b90List "M1C_^WK3eh65^'~EdNSP20[:X>N#J~JhJ+VPPCaG%/4H~P^Va)e%j)Yu*&>~h1HE$hP,z7mTPA~H'CTRGd?UF[gX_~J8`}vzfgFv'@|1~47@I,PR)'YoX5+~/bNMf/L`1[MYU1~%fXe:Ye[JTDA5?~~~~~"
def wild2 : List Nat := eval% b90List ":yV}4Zrn/^GJQ`K7YUC~/qb6O4q70g:W5::ja@c~%7A1^YZWt67W.?3itjd~L#GQbx^-G+:nP4Om)E~*^W6Up',]:Y&`K'ELr~$%F1vop;WB|d0xH]$j~+_fR#L^C'B(]aHfc'~UMew(w5?X8Cp]O4J~%10&FVgwnx8[H&L<~'rV:;.fcqhP&F.B~'W[Zj)`i)Nq;v,~4LK6'Q}|}O(]~OaLap%1f<f~i#b,Ao6.~S^g'p>"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
