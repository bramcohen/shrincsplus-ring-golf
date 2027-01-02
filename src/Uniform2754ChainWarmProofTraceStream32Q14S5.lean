import Uniform2754ChainWarmProofTraceStream32Q14S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q14
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
section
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
end

def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List ",LW2Oux6i^cpGL|ClTbdU'n~$8V/E;5I@zPl]J9Hney@+mQ~&B]00dbw/'oG5GFA^kksjz~$n[mou#]C53r6,SxFHKvf~O.`=s0<7',_ju7|+X;[~)yhaa3yz8qSu;z53R0~h#|Q8+eeFu#b]_NS~(.cw)O]&qVTyBb6~4cO_4{Eqo8hd5~~~~~~"
private def l4 : List Nat := eval% b90List ")jaa;+x./y7B)J~+/GSrSg2=I:W4|~)M@[.%_g)FUP**~&Ti/BkW9uwy7<G~&fQ'H=$E=w;cUA~%3rEI=TV?E;3s9~z5{p'2Wf<Z]fd~3U6+jJZ,%Gs:1~%20=&pO07bwj~*Vnzw&K$xu~~~~~"
private def z5 : List Nat := eval% b90List ")r'mh)YssD@$FM1|~$Lex2&>Cpr5bFPOS~)<W%'ZB09osDqpO~:L?{h9Il[g8.RK~(p6s&,}XVLC<?W~%L'}_z?}bej0}Q~|M*vR37Z$Rw,L~3c6P^q+H3k.#a~%dQh.F,DI>oj~$@+py[Jliha~$1T/,dfc9O~'A89%7`^~.w.S^;~4[zd~/W"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 14 1 1973034496424497208821206 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "k9e,#p+9K4?y%sE'VqR@c~,1R3pEi}]P;Y*Q`kqvCP`~<s#7D86v}fzLwi1Ba,la~1]_`Yj)#2AO_$QT2.su~&[v{]nt+6pe<=sjgjZ~X9}sXb@Gsai8?lZ8~(`C1Mr|SQxQdd6u~;:HZTE)2Dpr#g~~~~~~~"
private def l5 : List Nat := eval% b90List ")b$L{mo6@IIFf^~)'Jyz76oYzk(>q~'/`:(FMV0A@g%{~&g]KhMVhVvqSk'~%H)MKWMO]&Yh<{~$*Xu)i*k*T:Mc0~7O?pSl}DL(GSJ~&:5qc}4x$4D/~4+KU49MU2+~]M5A=%.d~~~~~"
def wild6 : List Nat := eval% b90List "$?b)9?24bVs&)<C~@5&:+eHrP4aF;Y~(4j(J}`*Wn'L0$~&jP@k?QfH0##L]~%H=U9M(PG|@;8A~$*[#J>adiO3QA0~7OPk(_:Y}(WPi~&;=jS@M}cK@o~88.&F`>wZ/~,kwV^u>:y~+WHNV)Q6~D8HAbP~vBLd~$Fr~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream32Q14
