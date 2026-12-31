import BinDifferences2752

/-! `bins(22)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 22`. -/

namespace Uniform2752InteriorBandSieveBinsData22
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 22 1420 "1KMp47?1!02i$KC6c!E>7J>i<01}G;2LKVB00;pG35);=02G1%6$1bP-EoirZ4d|EaTFF46c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYhyV@&0S1Er2?zxY1PcQS0^f6h0EdGB(}4iW01}D-34#E<0umDuo&XDl0L*~^4S)a#g#ZtR0OJS^0SpTY;B^iboB#p@2jO)T6N3Qu0umMyivS1(5f%{>6cV5S3L6Ox76}s+4Ga+y76A+m1_cQd6cG{&1PTKJ;&*`n?SudX01}V@1pyHfg8=rY01N>K34;I#g#hIN<9V9^;RED(6cd2~)Pw-bfdSlv00@8qXMg|%g8|f+016NR4GRej5)%dm1QZbp0|MoHg8{z)6omo6hXCA#0m6a+3jh(I01OHT2@wDR4Gaqk=6#m{zyardf&rn40K9?%oCFgR6cHAJ0BHacfB~nC016NR4GIhi3lS3%1_cBI6awgfivYHO0pg4SjQ|ms00s>Q6bTa%5&!`W3k(YBfsq170|yT3fsF!3g8^=U0t$ozLVy64gaTFx2@L@g3=|Rz5ek6-odN5Eivdx90#%0q3Wfs{02GD-{tgEY01W{P3JeJm5)%~cg^vJ>0qup40E>kJ$b$j)4+{wa5ef_q6cZ8#1O)@`hm8WHhya0z0Cfrr0SOTl3Jekx?}>{5aRKm&iUMMW0C9%^G6e+&1OxGllL9${09*<T3keYu5&;wn@{NZ8SON2mivjuq3=Ii@1W14Y{DJ^b0rZcA0n>;8MhOWL5fl>(0Sfhzg91DO_K|}F-GT#=f&>$Q06GEplY#&_00)8tx_|&RfB;be`IUhI;s6wZ01SZvlm")

theorem good00 : goodE 22 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 22 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 22 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 22 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 22 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 22 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 22 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 22 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 22 rows 2 2 = true := by decide +kernel

theorem rows_good : good 22 rows := by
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

#print axioms good00
#print axioms good01
#print axioms good02
#print axioms good10
#print axioms good11
#print axioms good12
#print axioms good20
#print axioms good21
#print axioms good22
#print axioms rows_good

end Uniform2752InteriorBandSieveBinsData22
