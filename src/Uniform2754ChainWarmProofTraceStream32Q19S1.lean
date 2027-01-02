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
def kept1 : List Nat := eval% b90List "&jB0Ul:S2=S8TxG=[aALkbYv=gIU~ZFPB*moP|_oHseMx(.0zn}ysa&Y~$WYO4e('/.7kG9$@^,z2%cbY?dl~$$vov,d3_>E^aY0MFP=.*u@)ob~B6wc|*LaSv0Z|<RzsP$)*3N<~)E_}+[vKDu}SDm%a}N<YBLH~y,0E;e]6r,I[6</Bo(Ctd~,9vyK6i]S,#K|g/sMPN4~jDk=P>9)u3.+s&Vzu5~'DVA$A<}4QE0^B,uM~~~~~~~~~~"
def low1 : List Nat := eval% b90List "Pr)Z{.pa/JJ$Hb~Wca%mRhZDJ|'#5~GOa29ZUO4gxEAN~KH|s+^HmMj;7D*~D/Nkwp/6]TizOu~@d)JqtKnk$SwZZ~58VA7l;3m)dZK'~/iLI*/Y6R^YvW,~)RKGZomiqI`xU(~%+dpBh$RSz85<P~~~~~~~~~~"
def wild2 : List Nat := eval% b90List "A(q{H:.x)][vu>xD;P'<~:3)O3cNI[ZmI@8b9gF,}~*m}fw:C^W?evl>*.uSMV~%3yrR;nHVbtnPC7&8<Iz~Iznl3?Ys[D?TP|gw?>7~(/C'_tiP`>,'_Kqz&PN~Nt4dvD;?lR5f&MR3_Q~%j_[m[3p^cY%RRLm*,~.[2*Xt$z%T['*udSH~;m43D@UUR(+EOLOP~:|<oJ.5q^oWS>C`~%,4L`BE4`_F1oN~1`Xbh_zR*5$g~kOe.(z=sxY~&5uq$Yu0y~,wbfQmI~:nR.h~H_2~J~%"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
