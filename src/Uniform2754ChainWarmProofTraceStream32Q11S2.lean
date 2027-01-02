import Uniform2754ChainWarmProofTraceStream32Q11S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "+sl<'r|sHb/i>%po+SRbZ[AR(6~|B}2))`7^x73xP3$1bNT_hD5&~%H2,%tysMi/&o=_gAZ$eb]pI7~$#q]vc)[)VG*ty:[v'VZ)g1y~5SI>,w#XPq;f8p@zT]F.2%~$}[XpqA/6c40j;2l:tFi.~0vmRDpd,3;78Dd.6@Ui~[FTpoNtvtt^Vp#B7i~$iCR#Z>IIsiQY2m=~&1SC{NW*^N&Is|~~"
private def l2 : List Nat := eval% b90List ")D$;LwGcN=aZT~*&d{]?M+L*EJZ~)+t8&n2(|w8}X~/knf?+rm;UbEO~2uhj7:dq,ax@|~RPB9,YcYcbZ84~y[C<A:l`|IfA#~A<{$h)VZv${#u~0T`y3f$$3eg=8~?K88,Vh&dT&1~~"
private def z3 : List Nat := eval% b90List "hGL&2Wxd(#U}GoHsE~@/8}vmtX3{u%OHY1F~%MjouJhAI}h9Iq}d%~8#74O<E$QV3F(W4'~&&:sKy_HlL|=faX0~GKA/&y1migE+Ix@~&@Nwku${>UOM(E;~7BX3df.OILlpDB~ySfG{S%>T%9w`~%+0@4i;P,+@S/~$]bORpbN;}{>~$WMIu8r#mL"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
