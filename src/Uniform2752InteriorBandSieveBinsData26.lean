import BinDifferences2752

/-! `bins(26)` as Python prints it, by `(M, eta)`, with the check that it
holds the reference `bins 26`. -/

namespace Uniform2752InteriorBandSieveBinsData26
open Uniform2752InteriorBandSieveBinsTab

set_option Elab.async false
set_option maxRecDepth 100000

set_option maxHeartbeats 120000000
noncomputable def rows : Rows := (eval% replayRows 26 538 "1Ll1W7>ED@2k3te6c!E>7J>i<01}G;2LKU@00;>b6A}>z2>=1<frtP>5C`gk6c!T{78DZ}5)=~_6cUF32mld*01X2a5fc)F015*E1_=#;00{^M3<L`U3IgkcfB;d00C|A`Z~zjD011Ksdjb*@5rY5=h5&mA4FL=b3hadr7K{J_1PASf6cd90h5`~65{m!`7ZDZ_6BH5_0SpZW1ql-r5fTdo3IhV}hk*coga8Bp5|97|01<=$289520q=>60CEBFiGTp^f&g^@5`zGCf&dSI0B8>l3keJo69xqY6cGvo0`ZH30OkM`g#hP=0CEfx69)+q009jQ3kvd$hX7dt^NoT4%Z30|4*?Ad3<(Pn6A}gm1OpWGkBb0M4F?nn6A=;s0SyZb3iXkJ0SyBO4)&3Q0SyTW4FMAj6cP&&3V{GS0r!)E06G{44gd`S3knPg5fT#=`IQU-3keYl5)Bj+fdF0")

theorem good00 : goodE 26 rows 0 0 = true := by decide +kernel

theorem good01 : goodE 26 rows 0 1 = true := by decide +kernel

theorem good02 : goodE 26 rows 0 2 = true := by decide +kernel

theorem good10 : goodE 26 rows 1 0 = true := by decide +kernel

theorem good11 : goodE 26 rows 1 1 = true := by decide +kernel

theorem good12 : goodE 26 rows 1 2 = true := by decide +kernel

theorem good20 : goodE 26 rows 2 0 = true := by decide +kernel

theorem good21 : goodE 26 rows 2 1 = true := by decide +kernel

theorem good22 : goodE 26 rows 2 2 = true := by decide +kernel

theorem rows_good : good 26 rows := by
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

end Uniform2752InteriorBandSieveBinsData26
