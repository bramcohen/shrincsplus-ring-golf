import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,19,1,17101809867907415414443072,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~X:lLQ'Wd3'02C~(9+r/nx`^EMz?~J%Ca([Nax,i?~+L0b9o#NkjVl*~S7ro<xq{LI@JR~$Vy)fTyLd8)S4~O^[q2wq@0D[B>~%q{.WD9dy*oBH~3&0K1K@yoFI~`(Trd5X^<~$oP]nVR}~&5XSZ*~%]E*"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "1;XwmE`|pqU^Y6S#f#6oe#8o}T/k*~'zV`@nD?/Rz/Nv5o.d(JB4aD)Ovla~7PoFXLy`79DcEWUy5Tbdrt/Q1aMR~C:B''2l>d%uPk}Y5b1mI_)tNi]i~@]wzcWymli=+Nnk7Vr@1PPi*c]~5hW`W=fwF%a%OfrqZ<e)XG77a~++tf>OF|q#5dzER2Isu,$@A'~%p4X@z(JPDm*8@<Vi8*^&{(~kA]j5G^H3c?HyUMY9TN95~3c2^O%0I1*W*mtcc}@A2~%o`U7s+r(s`l+]Nt{qH~I.u=hjsX2*3GI)6.t~'IKUKVNk1r@>5+;i~I5ppxA#TmC/kEi~~~~~~"
def low0 : List Nat := eval% b90List "M4DEwAG(OUOMK~_`/DKAn?{mh^W~$_g<kP8,:34y]{~%URQF=u$pVMg]X~Oz1'8RSH5C}|6~%>KO8f:h3LP+Rs~D$VfqWqVpMux0~$OAFQhZ%VP8cg^~1dL6'{.LdMt|3~$H&5}sx]?S[mo~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "$U;v$@ez8U}uF>vF1Xgw=~%L]+L^el[;[pYsX@Gmg|l~$f>j2+gv>]h%qgQc2Gu=B~e'XvD#gP9;N&d}&^&$hu~5BV8rKoKjEAs+OG1az9}~&6M&ud}7F}N}[v,x>?CS~HWd@?uRbm$+J_@+A}4}~&66F@ay>z|v:)adr.X2~46Ve4z$yr}fbbT]gL]~Rp{?gDbWX}uH%__%4~[siP]e>Soeyb#&W3~'QD>p)Rb#n@L;'Z~=qL*Lr5X25A4K~$@d4=i<GGGyp~'e2VuE,zZu~0xM}+o$B~>=yulX~IAv$~E,~%"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
