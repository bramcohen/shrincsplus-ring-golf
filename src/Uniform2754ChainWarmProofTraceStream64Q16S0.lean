import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨64,16,1,122362323676743858473291740,Cube64B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~nZT}jCaD$E`>H~*&<VkDggWOywC~&2lc])vX$AAcw?~2Zb3Zs<bHG|9A~$*q[JQ.@.Fbm5J~$et)Oyi7$Fta0[~?N]<C.7yzTomu~h#ALl4^Rw,`~$<F5s)ot)]~$B'rw.iq~_MUZ,"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "'0u&<L*`zQ_Azb;dXSV*$3+*n%L=]~$%^Hc1EGcg?al`.OqQJ*9l4s`rs3Z~%[V?hnK0TUg,?%VFd4J%Ug62gqi3~$|o'y=<>0/l#S0#&=ww#tNerPCt~j](X(wyN)QWWb]]RTbDMt`Tr@~5i#((txEbB/OiB?{Lo^ig+q5~&8rH$z0(+8+qM<6?PzyY:Zy~K<E2z0JA[&K>TZ873I%2y~'.OAq4qrsL0B,nVmNdz8~Ar}%+A5Pg0Hhl)^Lz<~$tm4`T}DVF6I0i,rC~+;Z2Ez34)8?xf4F~~~~~"
def low0 : List Nat := eval% b90List "$2Mr0N#wA3d[$q~'1x,T$eaOh:nVl~+=MKf_tQy0@._h~E|o[Ee{PN4<tX;~&=JfoJ`xg/weSX~+bu=1`&JH4kp:w~(bQN1b<tDl#KU(~+6:WgiS1;_l$0;~cBf|4V>zEcy#R~[4CaY_@z4%p)V~~~~~~~"
def wild1 : List Nat := eval% b90List "=}rUm(k`0{T)0&d>,X$9~GuqBE{d<G.7'QBin6+J.~:([v85NZY+'4uBUVHcoe~*y&shM'3[5lEE>U'5f,i~$qPMnrn63b`3Cs2l|V{o~>HNQ&<_@0>OMaz1]=DH~%wEOK|(]:[@5:=m#m8u~7rK.{c/4L%49@Dy,C,~}ouXts}gRJi9|^^;P~%YpiVXOj}%+TS):/?~%sacLwXk{ts6.g0X~31y&s@lmt]{Ywi~`Ua[yzZ^zY?h~$uc#WBy.=Yk~&eKz@cSOU~'M=+uI%~%NPs_"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
