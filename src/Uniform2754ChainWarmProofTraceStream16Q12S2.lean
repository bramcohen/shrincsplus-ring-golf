import Uniform2754ChainWarmProofTraceStream16Q12S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q12
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 16 12 1 590516952251468455727555 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "SDj<[YtF#7*KmItSLe,Ko=I<bb~(W0,In&>5XLVIn4I8[xeg3glg=~2<ia|Av,(p1HVo_p=w)Gs0[4#~)m<i.,[V^>Vdb{0>y}W9i;g^~$T?Uqdy_u:9Z7,yT@7r,E>,~6O<Lsf2c5j3L+'T}d9|5b~$[bzh]4Iz@'pidO;f3Dh~+a4v`|_XJoGfChG)Z>~C{^BfYC5i_od*nwT~spC.R+iL,4XttN~~~"
private def l2 : List Nat := eval% b90List "7lq;}f4>Z9;`~6/HnnBIU^<j92~,,5&|gc)?Ks}'~3jF[2sj(z^`f`~6L7O0,7O?#KG3~S<6Yb`j?$Yr's~O;6P|Y4Ki3;iv~Ad2'16*_B.*pL~+wts?)djLNRqQ~$>[@^JiSG^5XI~~~"
private def z3 : List Nat := eval% b90List "5Rt;nGalXOiFQtz)no~*iCUae|3?=FfC&KH:1~dgI[_HVEr=I86^GX'~)+9*Q$rc1vG*#)gAd~x*%_x.LvW<t^gF':~.tuLBa*rET</uiz1~$$X}nSakf,8ueT_7~(p{6VK:@Mr9FQz9~:;4MISF+O5lEb,~V8T8m.2=&FB]o~Q6@Jw&m.cr:A~{K?H_WKPVW~nwo|('u2"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
