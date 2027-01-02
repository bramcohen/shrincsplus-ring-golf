import Uniform2754ChainWarmProofTraceStream16Q16S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q16
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 16 1 2586557984927882803661983 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "+uGZV9oW>fh.#d1:K$;,<XG9.~$9/A'V].9fCU[*{1}uc&m%*<2~&S|gL=+7'XQCBWR^nG>??F3U~%A'/$gbEQBEp#]M|5Pa?oIp~i#&_]aMUu8V>H6'Z&FM@T~1rjk6_FLP<bnQ^(OM*oz~$xtK2//2wL_<2j+V:LV~5S<y&I&1[xM(s2Tu*~$@{Fg=rO1LcBrNm4~)?|}a',m8x5b`k~~~~~~~"
private def l3 : List Nat := eval% b90List ",_VwEqPk0@u^@R~,Up2DxDulsXZD%~,|b.@v_'=+8t^:~)mmhL0bVAsKj*Y~([TY^9(,p,y|x7~'=+58>u`7:joj7~&iW_)Q:`Auwl@Y~$E$p,n,bpV/J2S~M>'iQ^G3|#]O&~FE`d=/a#LWcF~~~~~~~"
private def z4 : List Nat := eval% b90List "0F'U+X6Vz,m3(hd/MI~&CEbL#U(>}.`FQLl+W~6:]3$*jgF8d)`kg2=~$&7ma_^|>*|hLc`*c~0Azm|(6Ae?6`jTg)~$Yp7p(?CSCe9*qD>~1FfLG(j=^erg#&2~s7[}kVkg@Z67>s~&gEYL1Ob(bHpjd~*b=a'S'q:?BD7~)vfr=yq0(>zl~JTyBYqVO2P~$lNG,ba(F~(K':y6h~/9=3s~29u~."
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
