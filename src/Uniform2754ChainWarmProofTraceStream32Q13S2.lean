import Uniform2754ChainWarmProofTraceStream32Q13S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "1PwhZ{Jqp1oYkc=NbXV7U+;D&u~$Y29Bg_<ON)[nyRFu0lKzFz>WJ~'.GlJjzy@}uSrVbYs)lBd0y94~%(5:iiTg@KN5vX/|2iD@xEo1~P(P`qD,LbwQPQyav|V8,VB~)FCv8;5ySss_g,'Get5pq~ZcA0kxsftp|'Luw$`RC~&`;,/8M8kh'}7JH8^B~3SP+m'{r[QHX{er^~QTYwi};7EB4f2g~~~~"
private def l2 : List Nat := eval% b90List "%@@6?B=6o4*|>p~%wu7CArwCH.a4?~&5]zD09lp3}8<m~&5g$>%j39plL3P~&L{B4O@u2.pwz?~$u4_AYYG}I_x%g~$J[B?rY@d3gv]F~s]lR8=6KGa>iP~?vlKk,hJL^Ns9~'f_2arxw;=''^~~~~"
private def z3 : List Nat := eval% b90List "6dr5Er[16fL5@?)u<=~*w[*G[tPPP(aqsy;@`~der>#`=;k?AN&jtuV~(zLP&<78k#qkfjqtX~ud$,??G>4l[Yj(;>~.X%PFo^Gese]kx4;~}(Pt3s6hc'J>s<x~(cB&q>E*}a;Yn5Z~9u)2_q7eU7y4wK~XRcTb7F&PygCd~PKqL[NlX|kqq~$I,h@N/7Bt)~%GRdQ|z1B~$oQ>hdF"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
