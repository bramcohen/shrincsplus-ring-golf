import Uniform2754ChainWarmProofTraceStream64Q18S3
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q18
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached4Grid : Proposal.Grid := eval% Proposal.stageGrid 64 18 16 303546076560533031818327804 4 cached3Grid
def cached4 : Bank := Proposal.retrieve cached4Grid
def r4 := patch s.q (s.rank 4 w4) cached4
def w5 := clip s.late r4
def kept4 : List Nat := eval% b90List ")?^VwVF||hl'iuE`S>`+g?&~u:IMu$YGY2e,6/X*bMVnN'~%]6WixDMmTK}C3UTv:Ev]?~$nULasnx{;'&dt@B>:E((~^.?/ze`vdp4oK#c`TH<~0[Gj}8Bac:d*hJCdr#~$xbb{<x$xPS)VM,$S~6]Qvb<xD1K@_7Gn~~~~~~~~~~~"
def low4 : List Nat := eval% b90List "3O9vHB>eovu27l9~3azf)|<2D1C?ZzH~.)gS<,lxE6`Tt*Y~+J1%oyeM&1k4<+B~(KT52wNbU|+.^Bm~&J(b&Ucr]oNvD{}~$.XmGy#,o%;vnEy~$w[vJDSb1@.:_y~2l:N92{uiDRJ~xO2EQ7}tV]~~~~~~~~~"
def wild5 : List Nat := eval% b90List "$AbyKbP`i}|KykrFB~>od62OLah&(9.*%Y~$LRQ9(}HKvi3'rc/~0PlVb)i0M}N)5tn~(qE,Y<mwkDd`usB~&Ng8O2OPGvCtNf,~$/%eiFm*K:0B@OM~$z18(VMbg7@K?k~<Ga'9Qxm8m9g~:G,h</9tpRP~8WumSbR{jW~$bkcI.sbw~,g;<nSE~OSv.@~$`3*~'5~%~%~%"
def bill4 := pin s 4 w4 r4 d4 kept4 low4
def d5 := cache bill4 s.q wild5
theorem fineAt4 : (List.range (s.q+1)).map (gross (eligible w4) s.q) = kept4 := by decide +kernel
theorem h5 : Saved s 5 w5 d5 :=
  stepSaved cached4 low4 wild5 h4 fineAt4 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h5
