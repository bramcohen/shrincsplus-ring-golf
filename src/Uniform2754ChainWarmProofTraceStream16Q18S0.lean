import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,18,1,7925875661574088883918455,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~~)wE*S=yLf,vJ%~.S<`XAdH.M*Dw~1*0D6>8[J?GV:~r,VS.DVWd/>~&5kta&&(cp~(W0&J8Cm"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "E8pb2|H@p'NL+T0iR.lPzXxBn[Iyx~3|XAI'{[4,^6DSqttD$]d&7h_M&w}~$$CI<sUcGf7QhT3ZkP:*?(S.)@Y%w~%d;mDBlOt*+Ld[gO{yCv_W=WsZ8D~'GEIy3d;r{5n=;.z}Wr0KJ9MMj`~'x8:awqIWgaR1+[,UAl[SHl9rx~',BNpnX:_ZbFZ<Y>G[a%JhRY9~%]7*zivJ9t|^;RC_{$+l|up?~$AHLl9i*m7I%Cf7*i2MAbk'~Sn*o}&k8B*aK1YbZWs}9O~3R%4Jcmk)LDS.T(B&}Qm~'&{aN,+g0SKBHs76>yy~ow?WQ@d@1pz+8MP2B~0>G#0,+)QgRWxII@~$UOpK])adJhc2?2~~~~"
def low0 : List Nat := eval% b90List "~~~~~~~<R)e,7GoXP1$+~'}<_@AXi::Jy2~v8nC30gn>'i>~~~~~~~~~"
def wild1 : List Nat := eval% b90List "$<c2_mUK1A`T0@2>*ZK8x~$vNqlq24vm.N''xg2ho)c~$=.eWTdo^[A1YC*K/&+[|~Px[q)7g4cz*1a&k<qkT%~/S'vUAozZOW$l^X%iXE<~%#}^Q>LOoVs?W[#>>DFx~9KvGr{Qq(wp|jQV2NwO~$f?Ov6GLy7A<uk#KbRs~*{=#?sD^U57}Iu|X,P~8d#jpKRL`,(r.,E<5~:@V4VCo*+S1i9iUi~$AVBr'l`>YDi&C2~(V|ZD|M5XMqrS~63:$u.zXf8d~Q=ldQ/ckp~xJ}V,WG~$65:a^~zns~F"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
