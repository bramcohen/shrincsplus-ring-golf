import Uniform2754ChainWarmProofTraceStream64Q14S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "9_WuE+={{j&ly+vF1>R7(@ZW~%v`?LwG:OQ>}2QD6txrnb-8'~*|/fHNK#dpxY321dqe5'v$G~'IVJ$'d./G<iLm9vsnZ#Hx~$4QISMWXgu:&[42^qsyhj~4^EZ%|@>o[^(OMEMk(W~$y4f{WD4M&2;6+gNkj~0_8D:Eug0SWs$4o^~d(7_r43uCm]zbd~~~~~~"
def low3 : List Nat := eval% b90List "$jaAgDZJA`wtP90~$c{s,%U].Ry#phs~$Z.>_SF.40:)DPs~$Uk;BPhU]bs_.q3~tg*CU^5nB(6I5{~aPH|c%A62_1@Xe~E{+s7=SI@^$p'p~(@55fJU/uN:'''~(ViBzp-/26c[=~6uBPJ<O/9Cz~~~~~"
def wild4 : List Nat := eval% b90List "*q}r:,pd++9zLCDOW~$wFY4RTmr=;'9FH4J~,]U[x:}:@=#*PI>f~NnV_aF9EYB;X/pB~)Cpd200tC+B)e3k~$FM.*6/I1d;m2#r~Ky+}EWuB]Q=_,m~(c}%,SHAf:A7A2~*(?{qo3yXf9r_~&TKNjDMHnP/)~&0U)g)tkX^*~/,M1s1c{G~B8h1(7N~S^#^'~EV*"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
