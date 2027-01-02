import Uniform2754ChainWarmProofTraceStream64Q11S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 64 11 1 39449749443630244342284215 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List ":_y9yluo=kLJyLaX$[@Td(vuMt{~&$d'=Gy(`C(HR'kef[l1]A:&4[,~)#6d:-:f14X1R3;Q%|3G&V_X)7~%9u|[v92g2y]8uj{zkOY*]dV(~F|4S?,2@QK>h%$ZlsWb;VAM~&g@uG{@D|GdhXOpDEiuLD1~9T>GVbl9@x_Ss`xk:[,i~$#+LXZMPg$)NHx_`;.<~%_(^R7:OY3WL/Ig><~'Lnt<NO*#BP:yQI~~"
def low1 : List Nat := eval% b90List "~R?s.':M1:r|pX~~~~g0O[Su65$P3#L~&/ATH*6ZGkyD-?~.S+MteOCh6Wc:s~'/VbUCF/ESBYC@~Ycw=B*h*WrePs~~"
def wild2 : List Nat := eval% b90List "?.oe4'RED46uhM9)RR~1rsn4zbo-v)z;b5{;/~%KENl'^6^J1u/zKmd5~N{bJeo;]dT&ovfH2i~+2n2A-ef'5uu|mvGx~$+XWG8p9#'8gI=1?H~,8.esTH)-t*3jjyC~XpNUxZR1pYAmnNS~%A-#;dG?|T)ttkG~(deNAY;dqm/:U8~'g@P@?jwy^_u%~']Zv@&=OApD"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
