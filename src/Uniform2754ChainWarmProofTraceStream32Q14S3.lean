import Uniform2754ChainWarmProofTraceStream32Q14S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 3 cached2Grid
def cached3 : Bank := Proposal.retrieve cached3Grid
def r3 := patch s.q (s.rank 3 w3) cached3
def w4 := clip s.late r3
def kept3 : List Nat := eval% b90List "$<T,WGSRhR;%1]emXOpctT2R)~2hAd$aI<WbBKk:VOfW*HeJ#%~L0a6Z,RJeE%;tTWET7Rr%CJ~:K1{HM(r3H]]3*3'S0*._U~),DG<m8SsIa2]R}KH3P8;~$#}Yd;7xXfV}d%Nd32<&~.$SO18A+*hldYEm4]K~k1ki+zG6RE'tBw'Q~&}VzBG);Fo3$;6@~.y09d@$otzc{h~~~~~"
def low3 : List Nat := eval% b90List ")x4Ut&a}{#TD$V~)QehnjRao;O)l1~)dRsQw(]Tc]$|#~'k7'z_bG]aeEK?~&M+{J'TNeC/)s9~%PY0FlhRM+AV;:~$Z2K2BS5I%2A_n~kiU>@:2YJAc({~+ZgfzA=4M?P<#~}Ro|ZyawYnO~~~~~"
def wild4 : List Nat := eval% b90List "Aj>^w35tR6;j/k8t3~*dJlHjwXlEe''EqOq~L$?g4r]?*/Ex?HM=~%/x&.Wa^/2R)t'$0~==v=..S3#*Iw+?o~&@$81nk}t:Nd8:0~@xv9+co`4Wn)L$~%V&u%8kWb_o$Zt~3@cqd7&^gHo_r~3r93w|(JN,RV~1vxr]^#|5y#~XC+/*Ba&`~$O9$hC[w~%;RYC_~$W2_"
def bill3 := pin s 3 w3 r3 d3 kept3 low3
def d4 := cache bill3 s.q wild4
theorem fineAt3 : (List.range (s.q+1)).map (gross (eligible w3) s.q) = kept3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 :=
  stepSaved cached3 low3 wild4 h3 fineAt3 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h4
