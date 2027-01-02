import Uniform2754ChainWarmProofTraceStream32Q16S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 16 1 3914122112914903339345742 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "$-nA((AL;4JdEI}/1F#m7X~0l%>N;rdM:?1K-pf@$$Q^~JEr^gW;0J'zPX+YR+`+7~;pH1,8.7s(m&{HKj/$+~*j{EcIQk<RWg2ga.}F~$Q3e*=`p3]:/fz5uv~5-B0fi&$D{&[BHN~$Ns`Na:9Vt%,G=~~~~~~~~~"
def low5 : List Nat := eval% b90List "-`j^X1T5PA(^T3~0>%uq/mb:n,raX~.>OEx$:Shmf:h3~)A8bl6@_KKa[6*~']jDD_rG=4zzdS~%'RS(C.nF%nAiH~=yxtKFw)a+b/B~1CdkTwGH%10a~$%u3oPc*T64~'pLr2-p1S~~~~~~~"
def wild6 : List Nat := eval% b90List "-XR5tl}I>1ZXOA.~%=w/$)eD2}C,a[D~7826K%g_f[Mcdd~)Vk1aKMbcJ/$6N~'_TQ-wb8{[8u9E~%'fz.7R5`5#S<o~={g$P>L}n=U<.~1N4wjKVU,%I*~$N4[8#:*2#)~$(Vvv|=tO%~zz9m0h=L~(O?G#4Q~:@7_p~kiQ~$c~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
