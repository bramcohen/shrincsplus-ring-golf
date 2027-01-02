import Uniform2754ChainWarmProofTraceStream64Q18S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "UqlG7Z_<%.5}c]?PygfZO1Wz~*8#MImb,RLDQ(0:5T+@`#b@0~8?Yt{t4{PPD+[Wq2[&aL>{K~2(LXjeXF7EE9YbqP#UqH-y~(FM]Pc&+>-.D+aqD=CU8@~$6Ik9d',%-8GI}2dAtOp~42&'DjWxoo2f=R-v|t~$|@s^[ed@x_)|cq;4~1lB}G2[H((px4JA~~~~~~~~~~"
def low3 : List Nat := eval% b90List ".b4tGKT1(:97uU*~/=9T0OqP$>2hReq~.h;VQc?y,&W/0Ju~+KU}kB3bdh,$]lO~*;+x$q*qbPzMwN1~'3K|gPG3$0|pE.?~%i@(_h/fgwC%X6&~i[R*&O3Y8}.ZOz~$K`D(X{+&(Zsu(~+B2MiytH]k=I~~~~~~~~~"
def wild4 : List Nat := eval% b90List "'H`5IzR*<.[?U75p?r~$0WremwS(D+'k;J,wj~)-qf^/zf@|*EIlZ5Z~?;y^vyC1<jYCkZjf~&]rEcj.{Zw#$Mw/c~Pa^-HYtet-,X^jm~)^cml6K_NxOT|d6~$%:;X<4L{6g9)U^~%Ho2EJeFNv9RWU~%<@?e<5,)j-jY~%.)>UJRGe?/q~2ugx/F/d;s~$&WQX=_X_~'gaU=L'~3Sh>I~MGP~q~%~%"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
