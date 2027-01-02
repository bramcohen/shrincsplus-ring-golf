import Uniform2754ChainWarmProofTraceStream64Q14S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 14 1 62889912767650867644102414 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List "'?#>Ptkbv3i{<P_TRs?o=*Qc.X~QwMe]EdKuIf/y)1Tl|5zz4Z=/~$BiTi3EVLisLM@a`D2{v@uaU#~d:GMw6F<v[$XK)up[WEiek`~4<4oR=#3{FWiD[M+vf'OjI~%U/K[2{{c36`C[`[V$/dz~;{OsL]0r9.>}xnWi;gy~$kEy(F_/RM}t(V#_{(~+]WYL.c;(*C)2])}~>GaCf}66bhXYd|~~~~~"
private def l2 : List Nat := eval% b90List "%%ZZx+D39r^n(Ez~$yI4V#_b;|M=Wd1~$vwX:#<x9?nm)aU~%'+k_G4gpK]P[)F~$NzaifM?q)wX#Ml~$2G=_Yj}P?Mf$:Q~cLn2^/LPYttKQ]~;BHi%Z5za)&Ktc~):f0`rX)bq_I{Y~&3y1j|daG.=B]~~~~~"
private def z3 : List Nat := eval% b90List ">ASSHQ1L[*W'8A:356~,?4S&G`mssQmWT{Nfy~gMt:Xux:5OMtjC,G%~(X=iW%?&W=}^7F2Z[~o+fNNK*tq8bk7:dp~,dzTrxFsxv_v/@IH~vN3<T4.exY<p4o`~(O:3.YV}[24<2aQ~>+1GUss^bz_s=x~S4s1W?Z7e6ilo~M5`M?kmIJ+IF~$fM)_.(:T8C~'E$Sjs93H~)^.8SF%~'Yy66"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
