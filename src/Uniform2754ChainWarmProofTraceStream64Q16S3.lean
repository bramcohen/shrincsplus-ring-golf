import Uniform2754ChainWarmProofTraceStream64Q16S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 64 16 1 122362323676743858473291740 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "Pi@xr_=unIzToc4vt8q$@)y9~))Mjjgp7m2yH0%m?2(eEjXM:~5)D#)?)o0bu|X'^[CM#8D_3~.`Y&yFxTf0>aWeP^oG<P|]~&@8<{0C`Fl9'QMf}(kEkr~]wl7Yz>@/]d_Vqf:lZO~*S%c{>y)_cT0EZ3Zp4~e/TEZ=v*rkfBN:Cj~'Ah:z[,r)n]84NV~~~~~~~~"
private def l3 : List Nat := eval% b90List "(jG0EKmqqd7'fSD~)>T=({zL;'vXI$>~'a;JqPQBsd+&x6y~&=XgG1gthPAs3f3~%u>.#}>5>=(XpHi~%%^g8jbD.'_%S9]~$$RNe@kICH[;ABt~HtbHPBaWlT,_NR~Fq1;i,'7<$h0E~$kIY{9Ga[6T.~~~~~~~"
private def z4 : List Nat := eval% b90List "u.yu}3ctY^0fElxEG~8;M#GZ*n7i.x,&_N]~$2G5`d9O(RhSZ+a5}~(6VB{J[H&^_SrM]K~biDyVtK_y&uNWQN~,`B1DRq$+G']]m]~$f)dwd>np_^@z`E~M#gye<52#&.A)7~VP7xN?2(rdOI]~HZwF}NW/y}w5~E#SM=F`pBf.~%(NV={H@zz~+U|>4ry/~=hwvUV~Y.)z~h4~%"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
