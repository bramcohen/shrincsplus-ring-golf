import Uniform2754ChainWarmProofTraceStream64Q18S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "Z6AfmMHY>)=K(#X^VXB_e~*hTb=a]R'%;K+NJW.r^(y~:`pi9ndrKMoask[$M1U<~3kg,D,WJa{Z79D'8p4}~(Vsk{ZH|;>1iqX&I+c~$8|imC7SBKP5cUcPc~3qrESNRH?]IZh<2~~~~~~~~~~~~"
def low5 : List Nat := eval% b90List ",DfSJgudPYC(jPs~+eJ(<[m7`g+Zv(|~,^I?5Nt4&/>/(Q8~(47F1k9wsXG^`=E~&V7t06NJ.c8b4+r~$+4v3A5pwIm4Z)J~$^[h]8/@Xumd#T~4_YJ@t)DQRIo~$Jvdgjx;'5s~+,q/'X|uw~~~~~~~~~"
def wild6 : List Nat := eval% b90List "HH&}n<@3sS@Y+}b~3Spwl.86[Xkenuz~.,61#o,Qy,kK]V_~(6#NV;U[P(==v^>~&V?gRj'EH6No0m@~$+5M*h}EbUzpJOB~$^`^I83PoQN*AM~4uH]](_Vjt]I~%Deg.<H;W5W~%3.1KS1}>d~$}M=TJ}aS~2ZA%yVN~y&i9%~'7Uz~2F~%~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
