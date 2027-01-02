import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨32,12,1,1311519765398628909436819,Cube32B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 32 12 1 1311519765398628909436819 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "(,P2kcy1g&D}cOyPvle)h{<mBz'/&~$RO;,vt9YcyEpYJJR7S(@w'3_rpjW~'aB;s5mq_k@9<rbKoR`Stq>K_{S[~'pJRBLZAiZ=7SaVv=bch.bS|D,b~%Zr7H;kw^]6<'s)0R#;51TS-:V~tFe,B)?w/wgHzmSI3$ax+t)L~5gePS=>kD_Ook1{fD^FF?T<~&+d28xMK^}V2/b(PG*XC]>~Ck8Z}FqBx&BG>atlB:i%~%c/r$^(vXNn`^7e?9|_~0D}kh8S>yG[-#4>6+~Jo[M}VjfTe`@kQ3~Y)E-S<yy^>GgY"
def low0 : List Nat := eval% b90List "~~~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "-V{)1w]HwlU8j.@>e,E~3Xl:Hfbq:gC,+4OIWZi~.ZsIO4tmvIooHXJJD,#~'jX)9#d9qCUYv%T{/d/~$<Y|]iAKO6XknCdG0Ds~84Td4U<CILMU&rh5P*~%b2zW#aackW7A_YG[t~7|{Q{@|xg^%Q<-T`c~$2sL:$T>f,D.c`4[i~&D@t:;8x.#[f|DE3~&u29h*@b]Y2;tW9~)d|MzD^xYP-D3~(4#RxmGSSxx"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
