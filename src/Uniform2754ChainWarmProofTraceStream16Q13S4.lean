import Uniform2754ChainWarmProofTraceStream16Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 13 1 768205702724696430747035 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "Db_lC=)MvzVk*WbI<2k&83w~'2U.qfV1q9N.d_k3+yZYPTF~/.=s'+5%km_Wn<vlQJ>]H5~(`[3$}4iMBL[Vz$n]Wrqa~$F4C09P++$n9,K3k?UP0~6(ch^.2zXso{JoB'xc~$h7^Gu<yYzKpj)$`Y~.ToiAo6;aG/OeB&~Mt?I*P9hQ71Vr~~~~~"
private def l4 : List Nat := eval% b90List "%CZ@rUDGQFTKwi~%Z/2;f12',e.*O~%[4AbozC_J<|?d~$YN:xSIGOZpAhS~$AXr9qi_yTr(+)~f%4[oGDV{$vM1~?9Ch}.tZw@:M[~)|W){O>0x+iju~&ZX@.,|MbL.k~.`l2*yK{gI~~~~"
private def z5 : List Nat := eval% b90List "++00<9;8S#8z=J/e~$bcPq;DXP?ccOr0&~*2Osm<c/LMU%tD<~;J]MhQtgfvHnv,~&mv%oN'8L%7`Cr~$'YQt2vju)do>w~Auum]JI*UQ<a7~*1wLF|eeO/Rg^~';n?IAi9v]RJ~$VX0#jCF9VJ~$Bw1VEuzAU~&ne$5d_9~)O^n@n~'{t["
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
