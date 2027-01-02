import Uniform2752LocalFourHM1Caps

/-! Statement and proofs; built by the lead before landing.

LocalFour, `hM1` with the interior input in the joint form `totalCost exactRows ≤ J`
(`Uniform2754ChainPhysicalInvoiceSplit.totalCost`), the form of the paper bound in
docs/reduction/Uniform2754WorkerThreeInterior.md §1 (`totalCost exactRows ≤ 2132570680/2^20`), which
prices only the joint total (no per-class price follows, ibid. §1). `interiorSum` is by definition
`∑ i, cost exactRows i = totalCost exactRows` (`interiorSum_eq`), so a later supplier of the joint
bound plugs in directly. Named hypotheses: `retain`, `joint` and `late`, with caps `F ≤ 1533.5`,
`J ≤ 2034`, `L ≤ 1144`. They are jointly satisfiable at the note figures (ReceiptSum §1:
F = 1064.010591209, J = 2132570680/2^20 = 2033.778, L = 1139739434/2^20 = 1086.940; or
L = 1199570944/2^20, the batched late target). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem interiorSum_eq : interiorSum = totalCost exactRows := rfl

/-- `hM1` of `security_images2752` from the joint interior bound. -/
theorem hM1_of_joint {F J L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (joint : totalCost exactRows ≤ J) (late : lateSum ≤ L)
    (hF : F ≤ 15335/10) (hJ : J ≤ 2034) (hL : L ≤ 1144) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  hM1_of_caps S hS retain (interiorSum_eq ▸ joint) late hF hJ hL

/-- The note figure of Interior §1 is within the cap. -/
theorem interior_note_le_cap : (2132570680 : ℚ) / 2^20 ≤ 2034 := by norm_num

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
