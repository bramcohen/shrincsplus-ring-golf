import Uniform2752FinalPProductRootCostV2N
import Uniform2752FinalPProductRootCostV3N
import Uniform2752SecurityImagesRootCost
/-!
Statement and proofs; built by the lead before landing.

Narrow copy of `Uniform2752FinalPProductRootCostV5`: every declaration of it that takes the named input is restated and
reproved here verbatim, with the input `[Fact (RankStepHolds sharedEBank)]` replaced by
`[Fact (RankStepHoldsNarrow sharedEBank)]` (`Uniform2752FinalPProductRankStepNarrow`; role 1: `A = ∅`,
`|W| = 1`, `L = ∅`). Namespace `Uniform2754.ChainDetailed.Product.StepsR.Narrow` and `Short2755.Primary.RootGame.Alias29.External.Strong2754P.Narrow`.
-/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankStep
open scoped Classical
noncomputable section
namespace StepsR
namespace Narrow

variable [Fact (RankStepHoldsNarrow sharedEBank)]

theorem rootCostV_product (k : Fin 3) (i : Fin 28) (h : (k, i) ∉ alignedCells) :
    Columns.RootCostV k i := by
  have hp := (not_mem_alignedCells_iff k i).mp h
  unfold isProductCell at hp
  obtain ⟨kv, hkv⟩ := k
  obtain ⟨iv, hiv⟩ := i
  simp only at hp
  rcases hp with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · interval_cases iv
    · exact rootCostV_9_16
    · exact rootCostV_10_16
    · exact rootCostV_11_16
    · exact rootCostV_12_16
    · exact rootCostV_13_16
    · exact rootCostV_14_16
    · exact rootCostV_15_16
    · exact rootCostV_16_16
    · exact rootCostV_17_16
    · exact rootCostV_18_16
    · exact rootCostV_19_16
    · exact rootCostV_20_16
    · exact rootCostV_21_16
    · exact rootCostV_22_16
    · exact rootCostV_23_16
    · exact rootCostV_24_16
    · exact rootCostV_25_16
    · exact rootCostV_26_16
    · exact rootCostV_27_16
  · interval_cases iv
    · exact rootCostV_12_32
    · exact rootCostV_13_32
    · exact rootCostV_14_32
    · exact rootCostV_15_32
    · exact rootCostV_16_32
    · exact rootCostV_17_32
    · exact rootCostV_18_32
    · exact rootCostV_19_32
    · exact rootCostV_20_32
    · exact rootCostV_21_32
    · exact rootCostV_22_32
    · exact rootCostV_23_32
    · exact rootCostV_24_32
    · exact rootCostV_25_32

theorem rootCostV_chosen (k : Fin 3) (i : Fin 28) (h : Columns.chosen k i) :
    Columns.RootCostV k i :=
  rootCostV_product k i (Columns.chosen_not_aligned h)

#print axioms rootCostV_product
#print axioms rootCostV_chosen

end Narrow
end StepsR
end
end Uniform2754.ChainDetailed.Product

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
namespace Narrow
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
open Draw2754P.FundedOffPoint

variable [Fact (_root_.Uniform2754.ChainDetailed.Product.RankStepHoldsNarrow
  _root_.Uniform2754.ChainDetailed.Product.SharedEBank.sharedEBank)]

/-- **`images2752.Security` from the reader, the rank step, `hM1`, `hH1` and the keygen floor.** -/
theorem security_images2752_rankStep
    (R : ∀ (a : ShrincsGolf.Adversary _root_.Alias29.U2752.images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Reader2752 a Q)
    (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
      (_root_.Alias29.Contest.machinePrograms _root_.Alias29.U2752.images2752 .keygen sk)) :
    _root_.Alias29.U2752.images2752.Security :=
  security_images2752_rootCostV R
    _root_.Uniform2754.ChainDetailed.Product.StepsR.Narrow.rootCostV_chosen hM1 hH1 hkg

#print axioms security_images2752_rankStep
end
end Narrow
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
