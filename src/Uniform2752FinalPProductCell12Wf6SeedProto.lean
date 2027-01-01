import Uniform2752FinalPProductCell12_16Defs
import Uniform2752FinalPProductCellCompact

/-!
Statement and proofs; built by the lead before landing.

Statement first. Isolated block-6 well-formedness seed `wf_ok_6_12_16` used solely so the
`Uniform2752FinalPProductCell12C1cProto` block-5 benchmark module does not pull `Cell12_16StepG`
into its build/replay closure (in full `C1c` rollout, `wf_ok_6` is produced directly by block 6's
own `checkedStepBank_wf_and_step`).
Namespace `Uniform2754.ChainDetailed.Product.Cell12Wf6SeedProto`.
Status of pieces: pure kernel check (status (a), zero open inputs).
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.Cell12Wf6SeedProto

set_option Elab.async false
open Uniform2754.ChainDetailed.Product.CellCommon
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private abbrev PW6 : ℕ → Bool := checkWellFormedAt 12 stateByRank9 6 Cell12_16.bank6_12_16
private abbrev SW6 (a b : ℕ) : Prop := checkRange a b PW6 = true

private theorem sW6_0 : SW6 0 256 := by decide +kernel
private theorem sW6_1 : SW6 256 512 := by decide +kernel
private theorem sW6_2 : SW6 512 768 := by decide +kernel
private theorem sW6_3 : SW6 768 1024 := by decide +kernel
private theorem sW6_4 : SW6 1024 1280 := by decide +kernel
private theorem sW6_5 : SW6 1280 1536 := by decide +kernel
private theorem sW6_6 : SW6 1536 1792 := by decide +kernel
private theorem sW6_7 : SW6 1792 2002 := by decide +kernel

theorem wf_ok_6_12_16 :
    checkRange 0 2002 (checkWellFormedAt 12 stateByRank9 6 Cell12_16.bank6_12_16) = true :=
  checkRange_of_cuts [256, 512, 768, 1024, 1280, 1536, 1792, 2002] 0 (by decide)
    ⟨sW6_0, sW6_1, sW6_2, sW6_3, sW6_4, sW6_5, sW6_6, sW6_7, trivial⟩

#print axioms wf_ok_6_12_16

end Uniform2754.ChainDetailed.Product.Cell12Wf6SeedProto
