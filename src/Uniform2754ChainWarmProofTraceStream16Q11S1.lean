import Uniform2754ChainWarmProofTraceStream16Q11S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "'Z.:c5Ry%r3zO$U)#q+MYmP4DfhZ~cXSO}NU9uW>_xv6>eVF^2r?)Ni'~$VXByAbH&p4Z:PiUmQ]itkyWvBl~W1sA1i<e,]h?7>i85mJ%XqsR>~+UlaU+id'^t3i'5nU|_f?d@K~ng9bR'Bt5{NQx92h*Ti38(~'TS%5`:'u'_r:'BEDg+)O~4POwDmQ*Y7T%x(D]P.b~Ke@,n{co*{M:Pe{rz~aV9QH66Z)ZX7?ZG~~"
def low1 : List Nat := eval% b90List "~~~~~~~~(2?B6Y'r=@I)C~$KlAFtfFZArO#~~"
def wild2 : List Nat := eval% b90List "$%<^'^NY|eYgL8nANv3~t'6{eq6kHSECWmjw8?~DY7K3D[D4gAMcrX|Ln~,MD[*K,7oom;W}p#Kf~$qFr8V1^Z3(6Bh'%@h~:=ArK${V:Tc'8[1xi~%*wQt[s3QH:>N$$ms~0%GdgjKZ/QO**Ut#~Q]g#mG|;y(;O}fp~$/t5%'WI8E8#30h~$&j/^TyeB<nmUh~}k?lapWHOSo"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
