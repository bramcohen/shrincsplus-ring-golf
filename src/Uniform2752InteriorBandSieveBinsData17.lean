import BinDifferences2752

/-! `bins(17)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 17`. -/

namespace Uniform2752InteriorBandSieveBinsData17
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 17 3339 "1It+s7@7bA2hCd!6c!E>7J>i<01}G;2LKVB00;pG3BCXd02G1%M*{!>&Rv=SsSpRxT@)4*6c!W{77`Q_78DYP00;mPfdCBy6cG~=oB#>|2@Qh)3;_uYjsOk-3!4BB01Bl55CH)Og8&H#1q=iW0}2ArUw{DLg8^NE0aO4IiU0|M0Y?H76A_*O3xxqBfdCDF00+<j4~7AT2n_)Y3kuO;4i>Ng0t5%rVH6XC0iyyE77~j92n7)q5fc;=pa2R82@Mtr6BG>$5rqH`01Sly5C98>01*HSm;e$03Wfj^01BJ{6c7On4F&}X6BH2=3j_)S0@GuG0jh)m1OO6{00jXN5`zJ=rvMCx0bj!a5QP8;g#o7l)Mc*$qXX4t6cd31Lxcg1fdfl~00@8rh=2eDg9AgG01ANtlnfLT2@w(u4HgL$5)l)C0h5IQ5daIA01^NSg#Z%(3X=d75CIJf2@Dbw1_cBZ5efqW)@OqQJOC7h13iZUoP`5Ff&dEu5vBkP0tXQZf&dNy2MN9a5CH%IfdJ6~*J-N(egW8Nf&(Fm0eXT2$pjM;6cHAJ0LuUpfCDFu015yRfB+|l01ANtet`jn0uc-ig#Zu$3xxm?01JZv5&;YihyW4*34sLrfdOiT026@%{0|KZ3<(Pn6A}gm1OpTT*=vgdYJdZ@i~|7x5vBkJhyf}B2NVf_0|u=C5P$(%1Pcrb+HIu-cLN6w+ii^mcY^}lfCJow1ag1^0RR+@01AKs7Ki`}fdN*40Dpo4)C3a|2@({50ak?o5daH-0gQkIIDi0`hX4`@2@L@g3=|Rz5ek6;LjnTaZ;Jw~fCSEl01Ac#6oCU|qW}y92NV$!6M+Fjf&*uX01$xyiiQ9X4hIeZ4FL-Z3<(hu6BONXqX8}f-f@osE`<e~f&>SP01ATwe~ADJ01=1;0)PQFfCaPw6oLYTf&iR>0)!6>2>}rb3=I?$5(WeX1K)Fv1zC;(8-fCIr2!j(1zLduEddi0g8&GD1~r2L3knMX2@w<u3=$LIb)NwT0pWFu1qq7*2Y~>OhX4wc2CM)Pf&+_!0Ed7BivSFP0Db`q4S)hmfdKUZ;&+Y&yo~}7f&l;k5upGKiU8$<0BC>!vH|0Hn*iYf<avq&Y?%PzkpmF`7KH$6g9If3<$J;eBZL6M2ni7r5&;Sn=6#m{zX9iclLOU(0X3HbtO5)T34sLyfCCi;1qK8I=zpREmWl={iU6sB0H_5N3jqr0fs+N$0qTLE15AVk+JFRIfdp0o0SkcyG6Cy@r~?&;0s;U4f&f4P?1hg2iUI9~odVAQ34s8HfdW5)0DuARhn@nUf&^}W1q%iM3=Inb?}>{5ZvpU$k^)_Z29X5{0R;x}i<1H~hycw43jy+thX7Rp^NorMKZOOD0}BfDkAeV7i~v9b4Gi^>f(obs_K|`BIEMgz0r!)D05F9EHUasSfdKyi34sRq")

theorem good00 : goodE 17 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 17 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 17 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 17 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 17 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 17 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 17 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 17 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 17 rows 2 2 = true := by decide +kernel

theorem rows_good : good 17 rows := by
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

end Uniform2752InteriorBandSieveBinsData17
