import Uniform2754ChainWarmProofTraceStream64Q18S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List "'x3Co]fVvS=D(NH$*+r5^=I~cM+Q5M(?-{2&<n^UH#<mh?~%*>XYX2G-+57Z'mvB4Y{Ns~$LLc#zNNY;vWAG<P<.tBv~Qcv)g64:cik^cD>dLCj~-JOaz|?##BFPC7;RmT~$['*AyYnIh]`IkLT=~2x=/hc'R,vN:Hs2~~~~~~~~~~~"
def low4 : List Nat := eval% b90List "08v,,$HH>eKMMM|~0H8(B+BB9Lkyvj9~+ZPxbvkf'$3#?g{~*5e];.A]3fq}]xx~'_%|y<M``FM3Rk_~%wmna[JdWw=;N=(~z.Wgdr*tf==){V~$`+?YEe7vQn>Lr~0*}atUnjLM<7~oOn4)YbbgK~~~~~~~~~"
def wild5 : List Nat := eval% b90List "$-E7u#S$rnQR|&)#>~9bm*p0?aLv%)q0aW~$7i%c^Gs`H(b*`'k~-bC.T$,-oGNBcp-~(#sX;i5nvU#a;hQ~%{r,VPjT0|NaS`4~zPZV$NWc76v/wW~$b=af]AfMe+zUm~8W+:/jQv$J&e~7%IkMm-MY$R~5Z:tTa(L3_~$TKMnnr)n~,-/Reg$~L]2|(~$YtU~'0~%~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
