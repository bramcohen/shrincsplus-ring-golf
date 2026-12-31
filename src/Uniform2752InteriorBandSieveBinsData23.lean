import BinDifferences2752

/-! `bins(23)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 23`. -/

namespace Uniform2752InteriorBandSieveBinsData23
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 23 1150 "1Kn{B7>)n}2j6oJ6c!E>7J>i<01}G;2LKVB00;pG34#DP02G1%3j+WF;B}4wVGsx5brcp86c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qe(3;_WKg8&H#1q=iW0}2A-cYpwQg8;dK0I&cOiU0|M0HXpD6A_*O3xxo@h5*C}4FL=b3gdYW7MK761PA1K6cd90)dCV05{m!`1rZhz6BH7h016NR3=IYa2@@0%5(@+h0|MoHfdI>d00aOMkN^b%5fXy{)S3Vcga9gq0K@_2eU|{h1Lu7d6M+GegaE360h)vW2!H`IfB*!80g{aX3J?Je3keJo69xqY6cGvo0_cB(0f7J%g#m(x0KkO-gn|GI01=b`3<?Jc5dZ-V3=0bBfs+8H0qTK*0cME+qJjcI1QQYz5f*{~SpX7%0c?W+3J?Je3JeJg5fc&y1q1^W0_%f|0GxmUos0oj01=A-1`P)k2@??#009jP3<~UpjREol2M+CpjREq50Xl#I#DoFa2?-4W6ATm*3lR!|0D}SUhl>FnfC2W5016Nh76%Rh4FL-Z3<(hu6BO@>ivV!}@QIE9ae@J_4+{wa5ef_q6cZ8#1O)@}i<1I6f&g3!3jqlc6bcLy6Y`CR09XO@jf(;MfdGC53jqxZ6BK~}w*mBzgaJ5*07eQ75eX6#3jqog^^t=BLIL)Xg981A02+b-Isx~Sf&e-I2Y~?EgaU#A`IUkK<AMWH0tE&H")

theorem good00 : goodE 23 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 23 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 23 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 23 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 23 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 23 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 23 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 23 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 23 rows 2 2 = true := by decide +kernel

theorem rows_good : good 23 rows := by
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

end Uniform2752InteriorBandSieveBinsData23
