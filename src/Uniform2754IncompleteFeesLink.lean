import Uniform2754IncompleteSeedForm
import Alias29PinAllInvoice
/-!
The fees of the seed are the invoice of the alias pin chain (judeallred-f1, CH40b).

`IncompleteSeedForm.invoice` restates the fifteen fees so that the seed modules do not import
`Alias29PinAllInvoice`, whose import closure reaches generated tables.  `fees_eq` is the link
`FeesAreInvoice` named in `IncompleteClosed29`: the restated fees are that module's `invoice`, the
table of `mergedEq`.

This module imports `Alias29PinAllInvoice`, so it can be checked only in a tree that has the
generated tables.
-/
namespace Uniform2754.IncompleteFeesLink

/-- **The fees are the invoice.** -/
theorem fees_eq (d m : ℕ) :
    IncompleteSeedForm.invoice d m = Short2755.Primary.RootGame.Alias29.Reentry.Partial.invoice d m := by
  rcases d with _ | _ | _ | _ | _ | d <;> rcases m with _ | _ | _ | _ | _ | m <;> rfl

#print axioms fees_eq

end Uniform2754.IncompleteFeesLink
