import Uniform2754ChainWarmProofTraceStream16Q18S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "/=:^oV*GI,wCBR].5.*W<.~$Z{UY=`:+k[9eVF}TvyYX+~'f+uMYyD^D)TXl:'eA96k~&>q<P7'^Qit[Xs@wF*gP~$2orQ^v5r05{Vg#VWz7~;*,3_b>GD=%$%;V{U~&VQR=w9slZ=&=;{F~EicaMhW.>X/G?q~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "GcGl/KQzx9]$m$~HzECW;D0j>UQG#~:h|g$SQX8zHg81~92fLi#OuNHwHS^~.j.h0:$XV*?4Gu~+I}a|TwHze1LHf~%c8<?tx.{%67Iq~&OfC#uTnIxqc&~>o,DNDRGG$*~$cTF0W^=Cm~~~~~~~~~"
def wild6 : List Nat := eval% b90List "':z7+K}&hD)w+PXp~v6B/x>%^_>ckIDf~'(wj13DE:`rVw=u~B@.r6XV1HIZ_4;~/Sga,T*U$jkANT~+RJ;mHs/my]4)^~%d$@p{KJtA?4Dw~&T<+.&E=tmA%7~P,vN2+.I|).~L@AtO$c}{z~I&qQZSzMM~&'Kx=Qs@~5TUc[;~sHdK~%}x~,~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
