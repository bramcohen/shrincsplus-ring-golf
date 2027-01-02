import Uniform2754ChainWarmProofTraceStream16Q19S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "-kk+7WlaAS&M.+59<a|JPz&GPC'0~$|LaWq7(hUu&hgAx<*ian'j5f#h6~(J<:FKqbQf>$K^=bKp9`K{:9x-a~&KcR8`0baWC5=Y(`Tg=Ap<2:Dn~$,V=$r4JBFx2WJ`#wDC#1]5GQ~7.HW+yzMn9wqYVMF?(/A{]i~%p=X#APAHRI}]dc@_M>6Ju~=u-A$MK[offzu?3[#dGg~%1{tn*LV|^`]E,UbtsA~.a::Uq_N9#5BhEZ{V~~~~~~~~~~"
def low1 : List Nat := eval% b90List "0K%#tjdCb^T|w$~3QU?{r>YY+(f0f~4/>rA:cJu2A6Uq~4lII(B^H9/EQ3m~:EJs_fxUJrJp3B~6U[{b+>b8B}ZQ$~2?qwg'3c&q[w<$~-LY7XE,fLBbw43~*<xn)vH:>KaUlA~%mF2yl].R_cJ*g~~~~~~~~~~"
def wild2 : List Nat := eval% b90List "b{7300do+d7Y9?Ht7%nE~_Ei_-*Eh5;bYgnOM?EA(~=Owzm$9+RuY21xbpE,:T~*oKGiT.BcaZb%y%`;xo<~$T>r>ASl}A|}|*:SUzy)~5oiXg,-zW1vPPvQ:q}E~$iN@s,Q.|.pS4dcj0y)~-Bwj_Krs0?ymgh3l<Q~J}dihMx$FU+{=pTZV~$#iFb+j+i?V%jHMoQ~|a@okogaw4R_)2V~+5YUJl0#UyvI}'~YR{Yn=m3;WkY~&4N$5F;X#L*~04_t;qe+-~Lo&5r;O~$+<^1-~$k<-~$q~%"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
