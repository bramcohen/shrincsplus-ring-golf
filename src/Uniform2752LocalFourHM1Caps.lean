import Uniform2752LocalFourHM1

/-! Statement and proofs; built by the lead before landing.

LocalFour, `hM1` at the re-cap of 27 Dec: `F ≤ 1533.5`, `I ≤ 2034`, `L ≤ 1144`. The late cap
`1144` is the batched late target (`batchedTargets.late = 1199570944/2^20 ≤ 1144`,
`Uniform2754ChainPhysicalInvoiceBatched`), so main's batched late chain (`weightedLate`,
`Uniform2753ThroughSix.fromSeven`) can meet `late`. With `ℓ = F + 0.123 + I + L + 9.199` the low
charge is at most `f · 2786.815191 + s · ℓ` (`deep_le`, `paired_candidate`; s = 5713/4002,
f = 5713/4379; ReceiptSum §1). At these caps `ℓ ≤ 4720.822` and the charge is at most
`10374.923 ≤ 10375`. Named hypotheses: `retain`, `budget`, `late` and the three caps, the same
inputs as `hM1_of_m1`. They are jointly satisfiable at the note figures (ReceiptSum §1:
F = 1064.010591209, Y + C + G = 2132570680/2^20 = 2033.778, E = 1139739434/2^20 = 1086.940). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The low charge at the re-cap `F ≤ 1533.5`, `I ≤ 2034`, `L ≤ 1144`. -/
theorem m1_le_10375_caps {F I L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (budget : interiorSum ≤ I) (late : lateSum ≤ L)
    (hF : F ≤ 15335/10) (hI : I ≤ 2034) (hL : L ≤ 1144) :
    lowCharge S ≤ 10375 := by
  have d := deep_le S hS retain budget late (le_refl (F + 123/1000 + I + L + 9199/1000))
  have p := paired_candidate S hS
  have hlo : F + 123/1000 + I + L + 9199/1000 ≤ 4720822/1000 := by linarith only [hF, hI, hL]
  have m := mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℚ) ≤ 5713/4002)
  unfold lowCharge
  linarith only [d, p, m]

/-- `hM1` of `security_images2752` at the re-cap. -/
theorem hM1_of_caps {F I L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (budget : interiorSum ≤ I) (late : lateSum ≤ L)
    (hF : F ≤ 15335/10) (hI : I ≤ 2034) (hL : L ≤ 1144) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  hM1_of_lowCharge S hS (m1_le_10375_caps S hS retain budget late hF hI hL)

/-- The batched late target is within the late cap. -/
theorem batched_late_le_cap : (1199570944 : ℚ) / 2^20 ≤ 1144 := by norm_num

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
