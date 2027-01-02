import Uniform2754ChainWarmProofTraceStream32Q15S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 15 1 2690730259613383279218683 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "$6RA}Ib{ygG#3Ovtg2CSFd2D#~1ZO1]Te^'RcJWa59+ooF6roo~L$TBGxG'#DwpH,3m57K+@T,~;l(:R'0(Z_?U8p*V{R;n?k~*EzYmY(l[UH,HR/cW-kQx~$Bp*,Xte[?ceb3>IL)U<~22MR`m5:U$X:ye0=R.~$BjXz[56UPNNBMdFr~*}*uw84-#0#ife&~;WbPuod_R7kkW~~~~~~"
def low3 : List Nat := eval% b90List "*Nq|]c088(F62)~*DfH{w<|.*cU1w~)CoiW<y}@maN[^~*4j80Y]x];Tm|J~'v+YIGEU}]S(H)~'B7=D@zC-ZCOhV~%U1%AO,P)b2}.|~$<lgt'uoqvAC=]~7Q+-gmm+psz{d~%MRh-kk)Taj>~~~~~~"
def wild4 : List Nat := eval% b90List "q#R>X%bV2scrNSh|R~79@hSn]i,krOV}kbJ~$4yvni;1}j-C,cS(r~(o7Qh%(5X=|j&lIT~iYpYdvq{WGdJfE@~,+R+?6@_m)@{WLP~r_N>><g?[2KYT|~)5mhfp.uy4[|`R~JH|:O*F;T3){>~Oz:L2JrMwPKB~KLgtFy9sU:<~%0,.)@{YJ.~*AY^|<in~4'V2*.~;-*u~2c"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
