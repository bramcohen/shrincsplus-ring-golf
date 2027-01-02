import Uniform2754ChainWarmProofTraceStream16Q14S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "(_Z*Sy]b${(;7S[]|DDlHRWYt:lz~x3PV{z^e_sN9#qCIaVhdg<yflpc~%=]U7a[dZbQk};>m}Q,8M(/rTUa~$*u}BP^eMu<wq2$|Gzoz'?1^_X~99rf9tfp3?905{O$Xq5asvp?~&(c<r=O3|a|yu:h4F4Rv_uD~<M{_$ma^l(@j@*$NT}j-=~$_zCP?-j{<W&Z)Xez;1s~*.0[:IWj,:2#K'Jwnr~8cq3_4BABR[:#50q~~~~~"
def low1 : List Nat := eval% b90List "$kf;s{IEv<%QL~~((_M#nH[gpEk0~0CH_tGYYxC-E6~6&UfE@n_#gngB~+_s`b/p@1=IdH~8]s1;CY%DK8w*~9)-FIq<5>|nMM~>`qd?)WnD{U0(~+etXCfG$*>$C%~~~~~"
def wild2 : List Nat := eval% b90List "dAlacaziMlsmV%W6DT}~^YYhz1LM&G1lHKifh:)~<B<'_}?/Mpk%)8_](0|~*J`q_S$+`&k,<V[FPWR~$Lr796aei@nW,t[4-Y[~4kstZLc)z@R$.jRa_?~$`E>>;</m9n0D&bIzr~,fs.';7$%yYTkAK*F~HN|P$RLpOQ{-dD[e~x>i+Zmv?T6p0;g&~swmk[I^fxW?p&u~&Ea,E|ze+_-9T~+`3Eg2xX$kh~0FCjg8<v}~,J{>SD6"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
