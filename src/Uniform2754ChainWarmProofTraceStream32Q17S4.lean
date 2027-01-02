import Uniform2754ChainWarmProofTraceStream32Q17S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "7w'D{qgy,2HN^?V8BrpzYcH~%k?.BA:H/Vh>*|dv&.A]Anu~+$.]jcVHGaljC=]34Rcp{E~(<r]/u7XU4j[R,]L6ve]H~$g?=vAu%,a?=Y<{;avuw~D(ohtcCNh|H*>Ip@J$~'W/T<1^<@PzoJ)0#V~NE]TG]nfDYpSYLK~%r;ZuP((%ZP$ek~~~~~~~~~"
private def l4 : List Nat := eval% b90List ">Dk<xoM1=8']qE~>n[(q1qIPeH8tJ~6>az'f}?MGjpl.~5{bB|K7vz8]Lwt~/MMKCvDwoN39|f~,7t8Aeg,dmz,1e~&M}+C09'd8`AlM~a<d0@hvR38=*Y~@4&fW.]R}xd^~$[CW&*5G|s[~~~~~~~~"
private def z5 : List Nat := eval% b90List "$qh?C5V|M73H9oIC_~I@1AHr$4GT?C2EsW~$srn7V{O/B#;Ffe^~)6=hA7O0Qk1<G41~i|PGeGg42u%|Mo~4X`0@KVWN@bhEz~'2>'6pSyP*(<.?~e9|$/1w.%;4Ek~O=_Sw`e4$Cu2~GA(Ph&Kfayl~D0NU7JBf[1~%A3bGQ#`D~/SZ_Kc}~O1}HP~$A&*~%R~%~%"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
