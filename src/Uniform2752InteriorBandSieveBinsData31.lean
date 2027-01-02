import Uniform2752InteriorBandSieveBinsTab

/-! `bins(31)` packed via ImageStreamCodec2752 + `eval%`, with the check that it
holds the reference `bins 31`. -/

namespace Uniform2752InteriorBandSieveBinsData31
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private def mStream0 : String := "O9LMQ0t5jL7ytnd93TM#0s;;h6d3>s4jdF56C4s85gZ2`2^;_%0URL!0RRsH90nW-91R>1926W991|P`91I);919!+910u)8~"
private def vStream0 : String := "ZsiaHTD$d(q?w@rQF70f5E)Bgsbk?~--3nbeO&car|}paxKiOvrN8H*m|NzwsW0e10Y_GfAh4VMsqotwW;MfT$+;NR?71Uth6oLq5-OIX^vGte1=$2kM3v#AV)TIQl-dV<d-Avdn#*Y1e@bLO*Tq|=kTVxwhe0X}%ZjfSlCdLgK%o5Le&7Xp=<Bo3yd}C_I2l~`tSLVWe{~9TAQ25vM1wlt`d7!dzXiqrPT~j_AiIbKZ;SL`#rK+`bN$h!f#@z_&?A}Fna~ut)q|}9XO`*L7wh3mi@F^N#jxVF*fIk`zsDMhFn|EQ?EoA!D`;l1$RMm<SmB$l(K)9jBY*CV04=f_1at2fpGh{C)<f~C<&Fzd?Kb#ip2-|ixdrjjw15EowE#G8#L;}&ur<mO%_e@O42i^VN=)lZL1mYb(~7Sa<X>Z@H{%<rHC=Dfanb1QovuZzOOH|>aN#S=qzW(_#NgFTZsjtE_P5D_pX_B2)sKx_#k-s^WPFyM>Nf4buwtA_$`#b5NiAEM{N#D^s2z7?nE|A=0l@76+y"

open scoped FastLit in
noncomputable def rows : Rows := eval%
  unpackBinsRows (Alias29.Streams.decode mStream0 (List.replicate 76 1)).toArray (Alias29.Streams.decode vStream0 (List.replicate 774 1)).toArray

theorem good00 : goodE 31 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 31 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 31 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 31 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 31 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 31 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 31 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 31 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 31 rows 2 2 = true := by decide +kernel

theorem rows_good : good 31 rows := by
  intro eta' he part hp
  rcases (by omega : eta' = 0 ∨ eta' = 1 ∨ eta' = 2) with rfl | rfl | rfl <;>
    rcases (by omega : part = 0 ∨ part = 1 ∨ part = 2) with rfl | rfl | rfl
  · exact good00
  · exact good01
  · exact good02
  · exact good10
  · exact good11
  · exact good12
  · exact good20
  · exact good21
  · exact good22

end Uniform2752InteriorBandSieveBinsData31
