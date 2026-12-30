import Uniform2752FinalPProductCell12_16Defs
import Uniform2752FinalPProductCell12_16StepA
import Uniform2752FinalPProductCell12_16StepB2Joint2752
import Uniform2752FinalPProductCell12_16StepC1
import Uniform2752FinalPProductCell12_16StepC
import Uniform2752FinalPProductCell12_16StepD1
import Uniform2752FinalPProductCell12_16StepD
import Uniform2752FinalPProductCell12_16StepE1
import Uniform2752FinalPProductCell12_16StepE
import Uniform2752FinalPProductCell12_16StepF
import Uniform2752FinalPProductCell12_16StepGJoint2752
import Uniform2752FinalPProductEBank

/-! Shrink2752.md, Fuse packed comparisons and current well-formedness. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell12_16.JointProbe

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

theorem step_ok_all (j : ℕ) (hj : j < 11) :
    checkRange 0 2002 (checkStepAt 12 16 9 rad12_16 quota12_16
      stateBankCell sharedEBank panelOnes panelMask j (bankAt12_16 j) (bankAt12_16 (j + 1))) = true := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact step_block_0
  · exact step_block_1
  · exact step_block_2
  · exact step_block_3
  · exact step_block_4
  · exact step_block_5
  · exact step_block_6
  · exact step_block_7
  · exact step_block_8
  · exact step_block_9
  · exact step_block_10
  · omega

noncomputable section

theorem roundOffers_Oe12_16 : roundOffers Oe12_16 = O12_16 :=
  roundOffers_exactOffersOf_eq 12 16 rad12_16 quota12_16 sharedEBank

theorem receipt0_12_16 : Receipt 12 V12_16 O12_16 G12_16 :=
  receiptOfCellChecks rfl checkRankInv9_ok wf_ok_all step_ok_all guard_ok

theorem hOe12_16 : OffersOK 12 Oe12_16 :=
  offersOK_of_receipt (receipt0_12_16 : Receipt 12 V12_16 (offersOf 12 16 rad12_16 quota12_16 sharedEBank) G12_16)

/-- Complete exact-pinned `Receipt` instance for Product cell `(q, u) = (12, 16)`. -/
theorem receipt12_16 : Receipt 12 V12_16 (roundOffers Oe12_16) G12_16 :=
  receiptExactOf (receipt0_12_16 : Receipt 12 V12_16 (offersOf 12 16 rad12_16 quota12_16 sharedEBank) G12_16)

/-- Generic `Reentry.CellTableCV2 0 11` for Product cell `(12, 16)`,
    parameterized by `(C, ν, Z, hZ)` and the status-(c) OPEN scalar root bound
    `hscalar : ScalarRootBound 0 ν Z L12_16` on roots `k' = j.val + 1 ≥ 9`. -/
def cellTableV2_12_16Of {C : Type} [Fintype C]
    (ν : Fin 12 → Short2755.Primary.RateAudit.Law C)
    (Z : Fin 12 → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)
    (hscalar : ScalarRootBound 0 ν Z L12_16) :
    Reentry.CellTableCV2 0 11 :=
  cellTableV2Ge9OfReceipt 0 11 scalar0_12_16 (receipt0_12_16 : Receipt 12 V12_16 (offersOf 12 16 rad12_16 quota12_16 sharedEBank) G12_16) ν Z hZ hscalar

/-- Concrete `Reentry.CellTableCV2 0 11` for Product cell `(12, 16)`,
    taking status-(c) OPEN `hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L12_16`. -/
def cellTableV2_12_16
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L12_16) :
    Reentry.CellTableCV2 0 11 :=
  cellTableV2Ge9FromReceipt 0 11 scalar0_12_16 (receipt0_12_16 : Receipt 12 V12_16 (offersOf 12 16 rad12_16 quota12_16 sharedEBank) G12_16) hscalar

/-- Projected `Reentry.CellTableC 0 11` with `Cst := CstPhysV2 0 12 Oe12_16`. -/
def cellTable12_16
    (hscalar : ScalarRootBound 0 (νCell 0) (ZCell 0) L12_16) :
    Reentry.CellTableC 0 11 :=
  (cellTableV2_12_16 hscalar).toC

#print axioms receipt0_12_16
#print axioms step_ok_all
#print axioms roundOffers_Oe12_16
#print axioms hOe12_16
#print axioms receipt12_16
#print axioms cellTableV2_12_16Of
#print axioms cellTableV2_12_16
#print axioms cellTable12_16
end
end Uniform2754.ChainDetailed.Product.Cell12_16.JointProbe
