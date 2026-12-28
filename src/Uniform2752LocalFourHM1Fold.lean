import Uniform2752LocalFourHM1Joint

/-! Statement and proofs; built by the lead before landing.

LocalFour, `hM1` for the InteriorFold allocation (docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md
§1): the joint interior bound `totalCost exactRows ≤ J` and a single balance `F + J + L ≤ 4711.5`
replace the three separate caps of `hM1_of_joint`. With `ℓ = F + 0.123 + J + L + 9.199 ≤ 4720.822`,
`deep_le` and `paired_candidate` give the low charge
`(5713/4379)·2786.815191 + (5713/4002)·4720.822 = 108096324908263/10419000000 < 10375`.
`hM1_of_fold` instantiates the proposed caps `F ≤ 1432`, `J ≤ 4271/2 = 2135.5`, `L ≤ 1144`
(sum 4711.5, as for the caps 1533.5, 2034, 1144 of `hM1_of_joint`). Named hypotheses: `retain`,
`joint`, `late` and the balance (or the three caps). -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The low charge from the joint bound and one balance on `F + J + L`. -/
theorem m1_le_10375_balance {F J L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (joint : totalCost exactRows ≤ J) (late : lateSum ≤ L)
    (balance : F + J + L ≤ 47115/10) :
    lowCharge S ≤ 10375 := by
  have d := deep_le S hS retain (interiorSum_eq ▸ joint) late
    (le_refl (F + 123/1000 + J + L + 9199/1000))
  have p := paired_candidate S hS
  have hlo : F + 123/1000 + J + L + 9199/1000 ≤ 4720822/1000 := by linarith only [balance]
  have m := mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℚ) ≤ 5713/4002)
  unfold lowCharge
  linarith only [d, p, m]

/-- `hM1` of `security_images2752` from the joint bound and the balance. -/
theorem hM1_of_balance {F J L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (joint : totalCost exactRows ≤ J) (late : lateSum ≤ L)
    (balance : F + J + L ≤ 47115/10) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  hM1_of_lowCharge S hS (m1_le_10375_balance S hS retain joint late balance)

/-- The InteriorFold caps keep the balance of the earlier caps. -/
theorem fold_caps_balance : (1432 : ℚ) + 4271/2 + 1144 = 47115/10 ∧
    (15335/10 : ℚ) + 2034 + 1144 = 47115/10 := by norm_num

/-- `hM1` at the InteriorFold caps `F ≤ 1432`, `J ≤ 2135.5`, `L ≤ 1144`. -/
theorem hM1_of_fold {F J L : ℚ} (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (joint : totalCost exactRows ≤ J) (late : lateSum ≤ L)
    (hF : F ≤ 1432) (hJ : J ≤ 4271/2) (hL : L ≤ 1144) :
    10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375 :=
  hM1_of_balance S hS retain joint late (by linarith only [hF, hJ, hL])

/-- The InteriorFold replay total `2,239,197,523` ticks is within the cap `2135.5 µG`
(`2,239,234,048` ticks, room `36,525`), and the Walk retained figure is within `F ≤ 1432`. -/
theorem fold_figures_le_caps : (2239197523 : ℚ) / 2^20 ≤ 4271/2 ∧
    (4271/2 : ℚ) * 2^20 - 2239197523 = 36525 ∧
    (958914184783 : ℚ)/10^9 + 105096406426/10^9 ≤ 1432 := by norm_num

/-- The exact low charge at the balance is below `10375`. -/
theorem fold_charge_figure : 5713/4379 * (2786815191/10^6 : ℚ) + 5713/4002 * (4720822/1000) =
    108096324908263 / 10419000000 ∧ (108096324908263 : ℚ) / 10419000000 < 10375 := by norm_num

#print axioms m1_le_10375_balance
#print axioms hM1_of_balance
#print axioms hM1_of_fold
#print axioms fold_figures_le_caps
#print axioms fold_charge_figure
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
