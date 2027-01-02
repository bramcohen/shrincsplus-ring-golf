import Uniform2754ChainWarmProofTraceStream16Q17S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 17 1 4400205352908925007059617 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "l3^Uenm$Ck;C*l{p`ffwM%[~-0}$*:POc@U-.o]`8l,(rqo~@VO7X6|c9kJF}.2]ic:e]$~6k=iD&P@tgxX&TyC`v$uu~)^+5Hq$(sD_XYuU1%Ndw~$FJ2#i#Ad2yd^cQ&](D~52qa=LP^v_>v_bR8U~$w'q2E9a}AwQu%K7~/kD*SQ=(5v+OB5~~~~~~~~~"
def low4 : List Nat := eval% b90List "2M0M>tjjd%45H#~3:T]C[{&xb@=B:~3>8)aPg;Cv=vN$~,?[FL^XiO;,?yC~,fJq<qE:RTBr=3~'c.?(t@rcYffEm~&**h2ld7W)5+5U~$*3atz4lv}<Knj~$>*_|OG=Z6LSg~)m}+#3-=FuQ~~~~~~~~"
def wild5 : List Nat := eval% b90List ")tX<}XLX9LW>cG@mz~$Uf@0EgQr?}uA}>bN~*2?pw}*#I+ez^aSA~:hPs+,s7RW+6U%(~%arck42AY]+:YHc~ELM5i<UWJ_0(6M~(qL?Adn}dvhu$K~$:Fa1s%JyZ9xf,~$}N-om^ZhDXR2~$]VhVi8M+1?m~$PeJCk77czI~,xqqfGulh~UFNB$V:~%/p?:(~(}M=~.X~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
