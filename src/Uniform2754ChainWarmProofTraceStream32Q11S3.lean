import Uniform2754ChainWarmProofTraceStream32Q11S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q11
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 32 11 1 1202124279565404851607556 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "Y]qe2s7:{3C)B'Hrtw81e0NK~)Et#o(+Nd.@oqG].y4jNJ%'p~4:TSycR.sdhKDq,B7j^b?CI~*,ruf<?Ev.uj5dkp{{@rK;~$KEjI3(2ziLN'gBU.5`gC~32*BTSj]_UNJ|$hq4(;~$0Xk8M^nv6lb&[/Y2?~((;tXxM`m]h'v^x,~2c12FHFS2vo9qq~~~"
private def l3 : List Nat := eval% b90List "`1@p{+kQTOkN6~zg46?K_peuz,G~$)74&seS+Z_tKC~%,+QW_U9[e/$TV~$lc:F785^.N;aX~$%+h%cQjyC0iN}~d;T|Tknqh7_h.~:^G10cCJ,xjKv~whYcxxQD%y33~$`oDVh1oy#.~~"
private def z4 : List Nat := eval% b90List "@2II1u55{K,q$%Q6~)xQ@%OLK8fUQL<Rt~F5G_fdsw*tmKeyl~$hs2LX2nr4%(^hi~:[wVpvU/nTockx~&f`]h,n@3QdJQg~zm;%^b#.xltu1~<+u2$El,X_j;k~};c;ZP}R#=*k~1l^Gv[f(i@3~/0(&#*AH^+~.hs0x++u"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
