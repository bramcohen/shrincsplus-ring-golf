import Uniform2754ChainWarmProofTraceStream32Q17S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q17
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 17 1 6049611941341120408428180 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "%G/^Waa_O@&vJCKqYU'rjdTIo~As<#sa,@TM:]0)a8d'8:^+7f~{*Y@U$xZ}G8/_xeG^{E8o%a~^}lb0%(n1N#]=T'w|YzFbJ~7_h?zRU@DErsqRi't}6+g~'2w}+}7SfGF(trvL6)Q'~ZDLv+$q]UjbBU**aEc~(m{V5|T_QMA4XDK/T~Mf8D|J}/4}U265'~%A%^g6F;hVIBdi~~~~~~~~"
private def l3 : List Nat := eval% b90List "<=&xOqqLXNn.e@~>qd5#t>QT$,Gm;~<Zqg8zn$NAjwfk~4=BJOCEUj<C@@$~4V1`&|)C(X$JxJ~,%:N}&7=_Te0x7~*)/NxysFwnIiEA~%x&$>@np%Ve5wi~Lsd{UU_j]Ac40~4}z_`Gu=x@0T~~~~~~~~"
private def z4 : List Nat := eval% b90List "*8oe%=++1UH`{InJ^h~$z1NRKaM[AdMM&)K#K~.]{B:VoCnX&2,o6K{~XNL1o^apDgxUjEWR~)tU=d;YV2W,;ETAQ~tgV+G@M)t[5SS_7~*R{VI=[*)ufk1dP~QpIhkX}.c8%{J<~%>4?hMM,w`hlJd~'=4zoxGh2x]?_~&u7pZ2O@icz+~=3>?p>Bgw|~$Gpir9,7=~(:V[v?g~2F%w1~?3k~E~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
