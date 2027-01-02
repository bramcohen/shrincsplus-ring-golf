import Uniform2754ChainWarmProofTraceStream32Q14S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "$<T,WGSRhR;%1]emXOpctT2R)~2hAd$aI<WbBKk:VOfW*HeJ#%~L0a6Z,RJeE%;tTWET7Rr%CJ~:K1{HM(r3H]]3*3'S0*._U~),DG<m8SsIa2]R}KH3P8;~$#}Yd;7xXfV}d%Nd32<&~.$SO18A+*hldYEm4]K~k1ki+zG6RE'tBw'Q~&}VzBG);Fo3$;6@~.y09d@$otzc{h~~~~~"
private def l3 : List Nat := eval% b90List ")x4Ut&a}{#TD$V~)QehnjRao;O)l1~)dRsQw(]Tc]$|#~'k7'z_bG]aeEK?~&M+{J'TNeC/)s9~%PY0FlhRM+AV;:~$Z2K2BS5I%2A_n~kiU>@:2YJAc({~+ZgfzA=4M?P<#~}Ro|ZyawYnO~~~~~"
private def z4 : List Nat := eval% b90List "Aj>^w35tR6;j/k8t3~*dJlHjwXlEe''EqOq~L$?g4r]?*/Ex?HM=~%/x&.Wa^/2R)t'$0~==v=..S3#*Iw+?o~&@$81nk}t:Nd8:0~@xv9+co`4Wn)L$~%V&u%8kWb_o$Zt~3@cqd7&^gHo_r~3r93w|(JN,RV~1vxr]^#|5y#~XC+/*Ba&`~$O9$hC[w~%;RYC_~$W2_"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
