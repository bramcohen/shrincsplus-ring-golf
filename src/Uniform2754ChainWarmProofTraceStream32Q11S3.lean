import Uniform2754ChainWarmProofTraceStream32Q11S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "LNNyg2c|ez}EeFNm:rngldX+~'x.KpEpng%Qs8L]S$M8U--M@~/d#n8C%E#Qa`YV#VB3*Bz)-~([/A.cD/8vb8/M=8(]9#tb~$0n2K-A;)4a6M1M(ugsDj~/Fb_IB<t>iZ6FPd1qV=~xzVU1W?v,X>g5f@0-~'<)'01rbuOUSA0X5~/d#3gBTcEuAIRr~~~"
def low3 : List Nat := eval% b90List "VeNljgwg|:<0c~n|Yo;)U7Vnwew~w;-(SV0/z'Mi@~$mZcY_}*/fH{Q;~$US01}|;y-?#6?~s`(bAbL'$[``0~Z@C3^QaP{O+I<~6l>`SW@13ONP]~m3x']m3+%{fc~$OXbj=j[c-#~~"
def wild4 : List Nat := eval% b90List ":mMyo2/{g;$'uUOR~(r+0.>jHUZ4iaD.h~@8xx%/,Z[4ZJt^'~$P`4aOp,@(}:jAN~6V6t0*RG@_r0MF~&7wH$%jg$fZA'l~o&|Nf}hw&<F1O~8)o3pOCt$gcuM~r(6`EbS3ET|9~/B,2?YzBy(2~-)?5mZ)VcY~,yi(&?jr"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
