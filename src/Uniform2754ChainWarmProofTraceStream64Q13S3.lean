import Uniform2754ChainWarmProofTraceStream64Q13S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List ";=EPj_W&P4lW3}>wyl}]_A+,~%vQ?R%t{XPuzBHl2K`d2nh8H~*e0+1Ts;Ru_um362IXTR9p#~&x7uj<](1HD56Fy]4H{u`#~zVVq^WZENjfMLK+Sn$t=~0V]L>'eG{<tv;,)5dC4~$7wYK[Dwk$5zQ*/*^@~*E6j|tuiYE52G7Uf~AVn76z4t#*9a_s~~~~~"
private def l3 : List Nat := eval% b90List "$jse}e)q#9g`h]v~%%jA>8Ixh1P6B}f~$l8B8hn?kq'/+]/~$5VI.KzRkFXZ{Mu~$'H>'n);e)m]p#K~R{+l+g]W]&]==V~98]'+<upZxv21G~'X,t5z1I'Lk4cs~%H8x9dN>+u^;Y~*(zQa*1NbEW~~~~"
private def z4 : List Nat := eval% b90List "%]J(m//bu9RdnDX[4~]Kn)qS'e[pBHxj?#~&+rm]TTR$rJH4FK6~2FzJ/RDv'QgQdL,~%i4u/R[`GxH$pX,~goo$quBjEN,uQB~;*ryk^[CF&)KgQ~'ckC'@^tftWg{D~%qg+9[1N^5nmm~$*f3DN>c7R{N~xH*33'g@+9~%_wo%<5rg~'Q]KFJe~&LuJp"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
