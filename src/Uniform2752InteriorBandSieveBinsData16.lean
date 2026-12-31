import BinDifferences2752

/-! `bins(16)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 16`. -/

namespace Uniform2752InteriorBandSieveBinsData16
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 16 3844 "1ISel7@PnC2g+9t6c!E>7J>i<01}G;2LKVB00;pG3CI8n02G1%Q3C)0%UPTNwGao)Srir%6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01CAL5CH)Og8&H#1q=iW0}2AoTYv!Zg8_Mg0dN2kiU0|M0b>FZ6A_*O3xxqTfdCDF00-Xy4~7A!2n_)Y3kuF%4i>Zk0t5%oT@(|80mcFn77~j92n7)q5fc;=pa2R82@Mtr6BG>$5rqH`01Sly5C98>01*HSm;e$03Wfj^01B`G6c7On4F&}X6BH2=3j_)S0?=Q90nvm21OO6{00jXN5`zKSrvMCx0e8~?5QP8;g#ph2(P6Uz%LCG36cd31j)VcVfdiI=00@8r!+-z;g9DD601ANtybKf*2@w(u4HgL$5)l)C0lS3&5daIA01^NSg#Z%(3a0=R5CIJf2@Dbw1_cBZ5efqW(_@1JivSdb1B{0O#DxQnf&dEu5vBkP0tXQZf&dNy2MNvq5CH%IfdKUZ)Mc*$rUBJuf&+1h0iuEhJOmRG6cHAJ0N(%-fCG1p015yRfB+|l01ANtrhx&i0uc-ig#Zu$3xxm?01JZv5&;YihyW4*34sM}fdPJo022TTk^mGC0SyWa2@4Su5(WhX0~7+*XNv)nfCLzf15p4GrT_+r0YU-?6bXO>R=ofafB}L83k(X^X{iM70|yS+X^jN$g99vp1VDrY>VN`002GY?3V;DVhyV(K0e*l0gMtGj1QQVn5)^;|euV%L01JQtw15PhfB>7101^NSg8&nQ0cr;c3JVMq5)lo70cryR6xnNw0{nmlT801$h6Id(1IVKQ3<L)h5fT%D0cwH+%ZUIGfdHPC01yrb4gd`S3knPg5fT#=+HI!+Rsq{>j{#PN20MZTe~SPLg96Wq015yRhy;3o0bYOs82}W50@Q*4pnw5Zg8&kM0ak|q5)cXr0SgQh4HOa)1_c8I0^Dzn1^A8uLV^Opr2#^L1^IyjYylG#g8&GD2I!3d2!jDK0tyKffdGmF5fa^TqX8}f-f@ZrsEYwEfdHe201A``a{v*61M-0aw1ETYg$HAZ2W$@u5eW(b3=$0#69fhY1K)Fw1zC*(U4j8701=@841@stg#jCj0SgKY3jqlc3KSC(;B}t?2La)AiUkRw0S5pQjRTO00S6BZ3kebt3Jn1h6a@wZ1LAkb1iXa;5QPBc2ni7r5&;Sn<9V9^;Q{1%lLTym0c(~68-fR<g9L1c0BV5+j{)U-q68zI2Oon0sDS{&1r!Sb3g&&60KWm}eV_x?g9fvR2EB&>T!8?!0qB3D1D1{fbcX_IfB>$51e5{kfs+SL0qTLD15AVgZh;8U0}~Mq41)lh0qcXR0~LY=Jb(r51^^5V3jyqfj{u1Q?S-5I&V~o61_}WM1_bVhpaP!(2LOczF#-YaiHiVl0q}{E2FQX2po0Kq0|o{0i<1Ubg#lUv3=Q&)hX7Im^NorO35Ni$0rZcA1zL&#JpuKRf(&#4_K|`J!-4?ffe3U03ip$M0NI5AB?0-BfB+bS3$g")

theorem good00 : goodE 16 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 16 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 16 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 16 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 16 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 16 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 16 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 16 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 16 rows 2 2 = true := by decide +kernel

theorem rows_good : good 16 rows := by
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

end Uniform2752InteriorBandSieveBinsData16
