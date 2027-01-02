import Uniform2754ChainWarmProofTraceStream32Q13S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream32Q13
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 32 13 1 1550109641706555465193274 4 cached3Grid
private def c4 := Proposal.retrieve cached4Grid
def w5 := nextW s 4 w4 c4
private def k4 : List Nat := eval% b90List "*3y+j:(=Y}Dt<]iRq%fW%kV~u}QB`Q5fr%drrN9r[]e3C=~%I^zXN`Vj?g%7tbO6Ii{GI~$8Km{cJS{,Sd0y$*71f</~>Wr)_2Syeq6O3F'u{[v~&s7E8dg=B#@7pfm_|h~EEt@}.>C%|Di5or{~%970]UOp[.;tXgj~)d.5OXV1ygL73~~~~~"
private def l4 : List Nat := eval% b90List "(Q,g^M+D=KNp3R~'ulI:Vm`w}@ewz~&g[0|y@25x?oTb~&3f<_[FGKT<#0/~%(O$p7V++jSeXY~$<vB72l%i1GBD2~Z*t[7>M}L+}bc~(qG8OxuaS)1IP~jT=9T&a.?Vd~%?/a'i}Y2a~~~~"
private def z5 : List Nat := eval% b90List "$p<%g:T+3USV*2Cl~F1l*x49wGG)0(CR~$^>nQy1TYZTb#w&~*|=0|TZdgq3J8L~%Ydj`%I((q}m,4~$C026v,?'>wEE#~Z`Zt)<qQkE_U$~(tffEOtdAfeJ;~w7p(9<O13'n~BES>AGUO2M~>.8zD=#P8~o3lj)<k~$HegCr~$*E8"
def d5 := nextD s 4 w4 c4 d4 k4 l4 z5
theorem fineAt4 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w4) s.q) = k4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 := mkH s 4 w4 c4 d4 k4 l4 z5 h4 fineAt4
