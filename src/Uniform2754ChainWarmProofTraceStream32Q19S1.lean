import Uniform2754ChainWarmProofTraceStream32Q19S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 32 19 1 17101809867907415414443072 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "%kSot)g4-8LdFc[j5Qr.;=qzp?{/~K`m.]:HnnM7,Oy%i%bo^G}wvqNa~$3A/L2|:i`K|2lj.`fCYcd?YDuM~iS(Q]n(%H;VReG{rGi${rsuQ-~:CwNXRV6.OW^U|_Cd[OL[>S.~'|xUN=g>.?B@c2'%5]e^_L[~g:JbYIZ0.To4yY0dS][&j~*M}ciej-FmK;KzRw(li)~]D-A_kZ<<(sOMO9x^o~&^YZeV#>.Jyu(Qt:j~~~~~~~~~~"
def low1 : List Nat := eval% b90List "Il%:iI<%PgLxx(~Od::ACvX^|^gmE~Ab@G9wn%vbJw_%~E*lY1`E[LO/$Kl~>j`c9.Y^m@4@SX~;nL`0,yE4'W++j~1u/+Fp|Ml%WK-)~-3$lA.(jSRLIP7~(]Yly`&4%}<-fw~$m<x.=U^LZ_='e~~~~~~~~~~"
def wild2 : List Nat := eval% b90List ":PVqn:}p&J|YLel|NMM]~4wYerIT%v4WPC6**0VYF~)@4c9AH=N}mx:*oXAnP<~$hZ[l^;MFBi>vi[6cx}d~B'>ENsr8fANacVnbWA`~'4G5)[84B#gtv*PD/`m~FM=qM5'++/jP)OHC4[~%>-JGbVdn}#SfzIz>(~+s?4&bMc.E$`rGLu2~7/?0dY&I{`PSiWS=~6^hm3nZtCG+-BRo~$mbexoh8d@>0b8~/*{|R9VjM@cv~cg;-YS'>$9~%wM_k{'&#~,<a(n5:~8nTTW~Fov~I~%"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
