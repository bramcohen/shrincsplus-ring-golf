import BinDifferences2752

/-! `bins(25)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 25`. -/

namespace Uniform2752InteriorBandSieveBinsData25
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 25 714 "1LJuP7>WP_2jzPX6c!E>7J>i<01}G;2LKV000;>b6A}>z2>=1+eTo1}5C`Xd6c!T{78DZ}5)=~_6cUF32mld*01X2a5fc)P015*E1_=#;00{^M3<L`U3IgbVfB;>C0F8kFga8tX011Ksj{*`C5sm;0h5(WX4FL=b3h99k7LWh}1PAJY6cd90p8^sV5{m!`1rZhz6BH7N016NR3=IYa2@@0%5(@+h0|M)VfdH3;00aOMkN^b%5fX<0iU1LW01|}&kOAz4j{uAV?S&K*fdMFl0Cs@^FoXaIfB@8j07DP~4GRej5)%dm1QZbp0|M@cg8>-;6ommAhX9O)0UUw=3knAb5dZ-V3=0bHiHiVo0q}`}0RD;qZh`@U4h;$n2@4Su5(WhX0~GO#i~whb016EU6bTa%5&!`W3k(YKjfDYL0|yTCjf(+R2?-4W6ATm*3lR!|08s(-kBR_L4hIeZ4FL-Z3<(hu6BPB4g8)JS_K|}CLI?~23keYl5)BlA0QCX`_mhACI)VT(3JePY3JDPs6chQCg#ZkL03!")

theorem good00 : goodE 25 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 25 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 25 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 25 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 25 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 25 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 25 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 25 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 25 rows 2 2 = true := by decide +kernel

theorem rows_good : good 25 rows := by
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

end Uniform2752InteriorBandSieveBinsData25
