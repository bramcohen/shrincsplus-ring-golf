import Uniform2752LocalFourNatural

/-! RetainJointPort2752, direct side (docs/reduction/RetainJointPort2752.md, text from
`RetainJointPort2752.py --emit`): the 26 dyadic caps, their sum, the rows `zRow` and the reduction
`directOfRows` of the direct price to `JointRows`. Imports only Uniform2752LocalFourNatural. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Finset Contacts Cover Batch Paths
open PhysicalSum.ChainRim.PackedRow.MenuDP
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

def numerators : List ℕ :=
  [0, 0,
   0x14c3d729565439, 0x33f6d926bf843c0, 0x2ecf8aa8fa9b7e00,
   0x17d7d4415cf03b000, 0x834772fa455558000, 0x21a12fe13807d20000,
   0x6d39479e003e680000, 0x1209cfc322a00400000, 0x28dff8bcb886ec00000,
   0x51f6ffe6654bb400000, 0x90188a01949c9800000, 0xeb48dba752040800000,
   0x14d5b05d6025db000000, 0x1a7b20bb2b8225000000, 0x1f0df65df98962000000,
   0x23de871709d00c000000, 0x264c6a02194cbc000000, 0x2860ba76338932000000,
   0x2860d9217c0bdc000000, 0x2793a8d3808d8c000000, 0x220521efd0f480000000,
   0x1e9f9a9ffdfb20000000, 0x1c07d42689fcab000000, 0x154b7153a1c8f5000000,
   0x16759ff855fd80000000, 0x10adf32cae3f1e000000]

def zCap (t : Fin 28) : ℚ := (numerators.getD t.val 0 : ℚ) / 2^71

theorem zSum : (∑ t, zCap t) = 2167998244393443554838009 / 2^71 := by
  decide +kernel

def jointTable : Cohorts.Offset.Tables :=
  fun _ q d => PhysicalSum.ChainRim.Temperature.joint sharedRaw.expand q d

def zRow (t : Fin 28) : ℚ :=
  (∑ k : Fin 3, Load.commonPrice k t *
    accountRate (lanes shelf (2^500)) (finalLane HistU16B8N1.catalogue (2^500))
      jointTable k t) * 10^6

def JointRows : Prop := ∀ t : Fin 28, 3 ≤ t.val+1 → zRow t ≤ zCap t

theorem assembleJointRows
    (q3 : zRow 2 ≤ zCap 2)
    (q4 : zRow 3 ≤ zCap 3)
    (q5 : zRow 4 ≤ zCap 4)
    (q6 : zRow 5 ≤ zCap 5)
    (q7 : zRow 6 ≤ zCap 6)
    (q8 : zRow 7 ≤ zCap 7)
    (q9 : zRow 8 ≤ zCap 8)
    (q10 : zRow 9 ≤ zCap 9)
    (q11 : zRow 10 ≤ zCap 10)
    (q12 : zRow 11 ≤ zCap 11)
    (q13 : zRow 12 ≤ zCap 12)
    (q14 : zRow 13 ≤ zCap 13)
    (q15 : zRow 14 ≤ zCap 14)
    (q16 : zRow 15 ≤ zCap 15)
    (q17 : zRow 16 ≤ zCap 16)
    (q18 : zRow 17 ≤ zCap 17)
    (q19 : zRow 18 ≤ zCap 18)
    (q20 : zRow 19 ≤ zCap 19)
    (q21 : zRow 20 ≤ zCap 20)
    (q22 : zRow 21 ≤ zCap 21)
    (q23 : zRow 22 ≤ zCap 22)
    (q24 : zRow 23 ≤ zCap 23)
    (q25 : zRow 24 ≤ zCap 24)
    (q26 : zRow 25 ≤ zCap 25)
    (q27 : zRow 26 ≤ zCap 26)
    (q28 : zRow 27 ≤ zCap 27)
    : JointRows := by
  rintro ⟨n, hn⟩ lo
  change 3 ≤ n+1 at lo
  have low : 2 ≤ n := by omega
  interval_cases n
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · exact q7
  · exact q8
  · exact q9
  · exact q10
  · exact q11
  · exact q12
  · exact q13
  · exact q14
  · exact q15
  · exact q16
  · exact q17
  · exact q18
  · exact q19
  · exact q20
  · exact q21
  · exact q22
  · exact q23
  · exact q24
  · exact q25
  · exact q26
  · exact q27
  · exact q28

theorem directOfRows (rows : JointRows) :
    directPrice (2^500) jointTable ≤ 918182972 / 10^6 := by
  have eq : directPrice (2^500) jointTable = ∑ t, zRow t := by
    unfold directPrice tableCost zRow
    rw [← sum_mul, sum_comm]
  rw [eq]
  refine le_trans (b := ∑ t, zCap t) (sum_le_sum ?_) ?_
  · intro t _
    by_cases h : t.val+1 ≤ 2
    · simp only [zRow, accountRate, if_pos h, mul_zero, sum_const_zero, zero_mul]
      unfold zCap
      positivity
    exact rows t (by omega)
  · rw [zSum]
    norm_num

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752

#print axioms Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752.zSum
#print axioms Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752.assembleJointRows
#print axioms Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752.directOfRows
