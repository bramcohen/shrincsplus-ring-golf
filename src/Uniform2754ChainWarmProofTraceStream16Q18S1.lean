import Uniform2754ChainWarmProofTraceStream16Q18S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 18 1 7925875661574088883918455 1 cached0Grid
private def c1 := Proposal.retrieve cached1Grid
def w2 := nextW s 1 w1 c1
private def k1 : List Nat := eval% b90List "1$rk8PORBiHLQ1s^&FRfw,fIKi#a~%BjO8zTYa2$[,$d8vj._xDGJcY?p~)8rww.)?d,V+p1#7897|gq6l;C^~&e9sW)EkTD<5Cl:iN}]'EtmI:9~$,{/^?q)GNe#tUb^x4**J<;WU~6S^0G,{+#)H0]/X{O?^7Sg]~%Hy%S2Cus4D6<Ny]_wBB1C~8^&Wt,:T#QVmug;b0a+8~$QF_/Lnbbh55H;&XI,t~*=YxM@@h^G=3JbG:q~~~~~~~~~"
private def l1 : List Nat := eval% b90List ")etbP,+eO>.rBt~*%[lM]4_3*%6Qy~+:0Ml)O>Z1LaZQ~,,YMqg;`9Z#4)5~,ECiCld>Ld&|)[~03//AmxI1$m5KI~,(]W`4+KVb/R:d~)xkVE;gnk@7Y9s~&g?CMu0jG8aojC~$4@)3R7UV.ZvXL~~~~~~~~~"
private def z2 : List Nat := eval% b90List "Hpb<v5vNc+=Z$B$}P?TY~FV`(T'o%uYD*[C:]9lpj~3CLb8W)bizpj[CWIJ2MR~'Se1``p<BIy0_>gr.,(0~tb/H}ApEh3$9a/*^=+z~.irCvbO,9&j3a`|eptk~$$15*CTB_{vERv)NAfN~(pdqUwLxf.X'<j:FXM~:ARF?K=0f0S|a5rPO~V%Y%{_W*gIE1wf'b~T'VFQsFGGe>vCEI~&wX5(ELTv)jwJs~:Jit1986Qs1R~$.UruA5;]PN~&jSc5ezCf~,Hja##1~4<hjK~5N.~."
def d2 := nextD s 1 w1 c1 d1 k1 l1 z2
theorem fineAt1 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w1) s.q) = k1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 := mkH s 1 w1 c1 d1 k1 l1 z2 h1 fineAt1
