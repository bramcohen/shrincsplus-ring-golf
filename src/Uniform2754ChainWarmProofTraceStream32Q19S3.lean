import Uniform2754ChainWarmProofTraceStream32Q19S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "%_/OI-OA8E*XC9'xL..ju1|JP~F)NVn_2f6OwH1Ri:t>L.1{]k~$2lxQCxM0)/*5l8%|7-,:6qh~sxm&x)iPdD=o.hw&KB:flY~Aw/{Zm[O>6)5TWdWjNM#&~*W*ik9EA@H;1LbpfU8ui~$>(zq*JuI7TLxnU?gjn~1sLE(imC/3,m1vl&d~$K48%NUl$L1$]X'?~+Z6uQhC%k|`Gx7~~~~~~~~~~"
def low3 : List Nat := eval% b90List "d|3JMi0/_}[l(J~^ndG:;/t4[H_1O~X1EZ<#|(wc58)w~_#ugF>#/$J<M8*~DnHodNUA)n/Ut?~C2zp]&D8@]*7y>~=W|6J#H^6a;j>(~-e6_7a(P3GY#E|~$zNGRhIrFL9u;?~ja0Gb39tAKFz~~~~~~~~~~"
def wild4 : List Nat := eval% b90List "B.3M19ns?m@zpImx=I~+]dlz6i%HRGONTzy&:~SwH4Rj_8g[RQ'm?6*~%iP*]|9:aa45S1F$|~CNm1Yf]u@^VgJ5zN~'6:z;n$'-.8r)hj3~Ffw{u]I-:h)e`O9~%HIb&}s:/e::L]5~-m.8qk&Qr7VIWl~7muOD+V?{gmgf~6TH[7kEEo.RO~$n+JKzBXnjP~/5q@'d0v)~dqPE9&O~&#$uHT~,WT0~9c~%~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
