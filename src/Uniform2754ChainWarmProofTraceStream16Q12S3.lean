import Uniform2754ChainWarmProofTraceStream16Q12S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "&PDOZ@'rx^g{y3I'mULrRS}A5~JlxO<7c$N>&/hpl@9:Ap%[`7~$18f_u;D8qsef{ySPO[#75zE~VbljNP;}_Vx&p*]lH[x,^Y~/ua=||[X9*.0QM/p9q<BK~$_^(6&H=h}:w|6v*:e@8~1HubR+3df5YtBGLHC%~nqH9FWe[?fg]RbMG~&1E.o3)1VX,17]Z~)bo=dRlo0Kgj2~~~"
def low3 : List Nat := eval% b90List "hOT0dNh2VF&|a~o)Lqe1gjDh`rW~$'1;JA&VrhYaKJ~$('6sPCJ;09[HF~$9+1Il9TcjSgVv~g:GCt{;_uA{6w~PT_zRj{F8|&u@~90DL2BZ|#8b0d~&k4X/Fu/wfh:k~Gwe{?I.tR8s~~~"
def wild4 : List Nat := eval% b90List "++z,W=zLbVvq&}nDE~%(do/,RMc);gQD/.K~.RKphjJPp`G%%VcK~V.RH2?YZu+sc{Yy~)l]pYh&S>4rFt|O~tRm.&YO|eK,WPQ~*q(0$(xR1gEw4:~dF_@LJks=gJ,Z~(X3<1aniB%=6M~'E#wq]F('#rs~&`.&I}IyA;@~*$xvjH&eV~)$]w2/R"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
