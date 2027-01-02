import Uniform2754ChainWarmProofTraceStream16Q15S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q15
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 16 15 1 1615475705646789592847409 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "]M;UE(YR>4KcG{ja6EGQCm^~*W3(+aR@c]@N<=KyrQxoiMa~9&#G=^aD*#&@|BQMD;p)HC~0CN_;LiTvIY6kUB}E=k.U~&V96B,0&YA}2jncIJC8=~]8f?hVTdaYRw9P*U#;~)iNom{SM;W'Z;0_x@~Wv{}J,(5V?tW]Ww~&/%j_9ko/Ur2qH~~~~~~~"
private def l4 : List Nat := eval% b90List ")ba694jjpeSXy5~)_z0uF(bITV(Mo~'P4dXFe<Gx<qDQ~'78BW7Y$KT.)R2~&)8c./')>8WG)U~%O,KRRwjSAw[7&~$,%Qg}i9`$zBs*~>FgXuIV11)N`l~=K,xUnX2qWj>~$2;q9G<|}c9~~~~~~"
private def z5 : List Nat := eval% b90List "$+:0s]4n_8?@V]Yt1~97x|uN:YRt(>Owe|~$&uYo9$L<f5]8@tA~&C9*86Bj|TzKN'c~Go;>=t/@1M$aou~)cF}A|IFYxG9j7~$P+jiqZoc;R6{}~@_`KGRXY@9w&d~F(Fj5fU,)u3y~8@Pf2&jY9:G~6'EN?v|M<,~y3%=slZI~&2Dz[{V~*3aS2~,vU~+"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
