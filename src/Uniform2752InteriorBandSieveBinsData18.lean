import BinDifferences2752

/-! `bins(18)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 18`. -/

namespace Uniform2752InteriorBandSieveBinsData18
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 18 2881 "1I}Fz7?=P82hd**6c!E>7J>i<01}G;2LKVB00;pG3A6wT02G1%Jp%v%(P5YXoe&4oVH6e<6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01A}=5CH)Og8&H#1q=iW0}2AuV}Jn7g8@N-0XP5>iU0|M0V@I$6A_*O3xxp^fdCDF00+SU4~79{2n_)Y3kuX_4i>Bc0t5%uWfT*G0e}J$77~j92n7)q5fc;=pa2R82@Mtr6BG>$5rqH`01Sly5C98>01*HSm;e$03Wfj^01Aiz6c7On4F&}X6BH2=3j_)S0@i1N0fU491OO6{00jXN5`zJZrvMCx0Y|d{5QP8;g#mv7*J-N(djr^M6cd30_=Evvfdc@900@8rO@IIdg97-Q01ANtYz!0=2@w(u4HgL$5)l)C0c(W-5daIA01^NSg#Z&13JVqi4GRej5)%dm1QZbp0|MD=g97aU6omrrhXHhj0`P(W3jh(O01N^L5eb3-4gm)Vt^g1L00DsjtpVC?rvX+0+iijZ(TM?4f&^9s6A}~=7J>k`01|)#*Np%Q01<!yCx-wEfdN*50bK$S3=M?<5C98>01*HSg8&i%3=N0?5)c6m3JeJg5fc&y1q1^W0^Dzl0YZQSP>cex01>7D28aO?0tXZcfC9Fi01$uyG6V|@3f*y`1OEdD4&HH%1OI~pjDQ1pgai730mT3mjQ|RO1zLyz3V{JGfB<`f0)zw;5eX6$fB`Or01<%&at8qu3=|Rz5ek6;9RdR1bBh9AfCNN_01Ac!o`C}bqW}y92NV$!6M+F7f&&GH01yrb4gd`S3knPg5fT#=;B}t?2m#@Bj{yjU1pR^ok&6Hdg90&$015yRhy#p(0T2%h2>}rb3=I?$5(WeX1LAj$1ig*`^@0K>r2zGT1ipg+<q8V{2@w<u3=$LLd7A*?0pxj#1Z|4|;eh~qhX4wa1?T__fdFa&3Jrh(?|}f(0p)v+1SE|C#)1Ic01=x241xf|g8*890F(jdeU|{g0q1>+1J;=UzlZ{(g#cWG1DOHnf35?Ui~y+!2@w+#0SXl9fs+8G0qTL315E%Djside3=Ii^1W14ar3D2B1Ow}XqXQO-0XTsGjs+A80SfGej|Bz+?S-8J(0~K6fdi@m0Skcxm;vsGpaP))2Z9Hu004pjGy(64ivVx|@QITGUjPY#1_glu<ADHX0r88K0yY2#fdD552>=WY3jy+thX7Uq^NorD_J#$F1quNL2K0}K0nUg3o&yU3^^t=BKLPfUf&%e{1f>HD3ip$M05pXFD+3J-`IUwMQ2")

theorem good00 : goodE 18 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 18 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 18 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 18 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 18 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 18 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 18 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 18 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 18 rows 2 2 = true := by decide +kernel

theorem rows_good : good 18 rows := by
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

end Uniform2752InteriorBandSieveBinsData18
