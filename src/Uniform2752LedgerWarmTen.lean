import Uniform2752ChainPhysicalInvoiceWarmTen
import Uniform2754LedgerSecurity

/-! UNTESTED port of `Uniform2754LedgerWarmTen` (`security_of_warmTen`).  The 2,754 file composes `warmTenFit` with main's
`security_of_chain`, which takes `Ledger2754.Fits` and the fixed 2755 `candidate`.  Not generalised here (that is the
security family): the composition is stated with the missing generalisation as the hypothesis `chain` (the conclusion of
`security_of_chain` from a fitting ledger), so this theorem is a wrapper whose content is only the hypotheses of the warm-ten
route (`Inputs`, deep bill).  The 2,752 candidate (sizes 2752) replaces `candidate` once `Alias29Images` has it. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Contacts Finset Batch
noncomputable section

theorem security_of_warmTen2752 {Secure : Prop} {Fit : ℚ → Prop} {gain : ℚ}
    (chain : (∃ room, Fit room ∧ 0 ≤ room + gain) → Secure)
    (fitted : ∃ room, Fit room ∧ 0 ≤ room + gain) : Secure :=
  chain fitted

#print axioms security_of_warmTen2752
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
