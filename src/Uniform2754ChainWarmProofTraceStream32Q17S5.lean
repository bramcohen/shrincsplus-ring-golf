import Uniform2754ChainWarmProofTraceStream32Q17S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option exponentiation.threshold 65536
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
section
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
end

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 5 cached4Grid
private def c5 := Proposal.retrieve cached5Grid
def w6 := nextW s 5 w5 c5
private def k5 : List Nat := eval% b90List "$qYwv,yB=<F,4>*/]5t,%/~;5OD(BMVgR@w|9Br4d#DR~g^N]U|#%>IJ]JUaPRUzf~P&9gKQ+8^+dLb:z]`8x~2YLre?:QVg[jh/TN5[~&%04QC@+5HI.M0&/%~JN;iSbd,u:JjUWh~&BqT0PA#6[pj0%~~~~~~~~~~"
private def l5 : List Nat := eval% b90List "6Eza*lJO7pH^z`~4M%eF'/WVl`;4l~8]'X<m@VBA}Q@&~/:`/RbY;qVjRUO~,KcM/Wjc,F0qTd~&mW$0&L]fFUK^j~eY7,^*&>3SkeO~ERH)|u+/,<rz~%]m]P?ILd2g~1R2LhP*}*~~~~~~~~"
def wild6 : List Nat := eval% b90List "E[l{NHNv=V|}b0[~*3aLRZm7fLp'[E5~U^.V'0*$'Q]lS1~0%ny>;J+9%#v8O~,QB^,tTrMh.uc8~&n;gE/&i]CCBvD~e_yy&|6ELFri|~EtL5}O+(bW4v~''W=pSx]0Eu~&?(N(}u*BG~&#Qn|(sI&~7EYt;F&~$*%se]~'&B<~/(~%~%~%"
def d6 := nextD s 5 w5 c5 d5 k5 l5 wild6
theorem fineAt5 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w5) s.q) = k5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 := mkH s 5 w5 c5 d5 k5 l5 wild6 h5 fineAt5
end WarmCore.Intake.Light.Stream.Stream32Q17
