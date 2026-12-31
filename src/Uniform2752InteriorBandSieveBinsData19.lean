import BinDifferences2752

/-! `bins(19)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 19`. -/

namespace Uniform2752InteriorBandSieveBinsData19
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 19 2456 "1JPj)7?uD62h(E?6c!E>7J>i<01}G;2LKVB00;pG390}J02G1%GXnqt)Mb_ckq`&fWfT?@6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01AZw5CH)Og8&H#1q=iW0}2AxXMg~^g8?Oh0UQ7liU0|M0S^Ka6A_*O3xxpyfdCDF00*)F4~79m2n_)Y3kuh14i=~Y0t5%xX%rKK0bK$T77~j92n7)q5fc;=pa2R82@Mtr6BG>$5rqH`01Sly5C98>01*HSm;e$I3Kjtj4F&}X6BH2=3j_)S0@-VU0bGOt1OO6{00jXN5`zI{rvMCx0WYHf5QP8;g#lLq+HI!+Qv=&=6cd30t%LzRfdaLJ00@8r5`X{%g95Fa01ANtL<|%Y2@w(u4HgL$5)l)C0YilV5daI201^-Z4GRej5)%dm1QZbp0|MM{g94ra6omqxhXG850-=Hc3jh(O01N^L5eb3-4gm)Vo&XRB009jQ3kuzFqX8}f-f@Bgfr$Ysf&=3O6A}~=7J>ky01|)#hm8OV01<!yCx-wEfdMXo0W|^<3=M?<5C98<01<-$91aQ$2@4Su5(WhX0~7+^bBh5SfCBD}0%HIXrT_+r0Q>?66bXO=XpI06fB_5y3k(Y2b)5r=0|yS_b&Ugwg91K)0~Uk>gn$8y02GY?3V;N`hyV(K0SJHqcY^{p2n_)f3=|Rz5ek6-_W}aqcZ&iNfCIdS01Ac!DuDu`qW}yQ2NV$!6A2av4gd`S3knPg5fT#=<9V9^;sNA&j{xF@1Yv>$9g6@8g8}7;016Ka2>}rb3=I?$5(WeX1Lb>-1SO6D(SiZooB+{+0K*Ck0SOTl3Jekx=6#m{zX9iciUZe+0Kb6%X@>v`hy@@341oY#0SXO(0iA&WwE^gVjsuvD0fvGAzyJ}501Sx$se=GcfB=30>4B2~r2*=JiUUrX0HuHcP6Y`O6A}Rwf&wA|>w}^L7mEOo2?-Jr6cY;p3hafC0E+?bg_Q!)01|`&A%*}zf&hU5?uVcPq5ubi20nlQdVm6U0q=>61WEz$iIW0gfddf$6oCLTfdFR#@r#oJH;MpT0rHK909FC>jfw@%fd!5O6A=vzg8;Pw^pA@HH2?>J038Pj01OQa0rioC06+ouk%9s=h6I=e3IPTM_mhACH-!Ll0}KuMm4O4jf&d)")

theorem good00 : goodE 19 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 19 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 19 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 19 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 19 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 19 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 19 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 19 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 19 rows 2 2 = true := by decide +kernel

theorem rows_good : good 19 rows := by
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

end Uniform2752InteriorBandSieveBinsData19
