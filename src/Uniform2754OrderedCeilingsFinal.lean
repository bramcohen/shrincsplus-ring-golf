import Uniform2754OrderedQuoteCross
import Uniform2754OrderedEndTicksFloor
import Uniform2754OrderedRowsStored
/-!
UNTESTED (not built by the author).

Piece (58): the ordered branch with the `1 <= endTicks` input discharged.

`OrderedQuoteCross.endpointPriced_of_ceilings` leaves `CensusMass`, the quote ceilings `R` with `hy`, the class comparison `hc`
and `one : 1 <= endTicks` on the ordered cells.  `OrderedEndTicksFloor.one_le_endTicks_of_cell` proves `one` for every
`Link.Cell` whose end-table row is stored, which `OrderedRowsStored.row_stored_of_cell` proves.  So:

* `endpointPriced_of_ceilings_final`: `Link.EndpointPriced` from `CensusMass`, `R`, `hy`, `hc` only.

What remains of the ordered branch is exactly those data items.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem endpointPriced_of_ceilings_final
    (a : Link.CensusMass proj (ProfileFit.massFn ProfileFit.massRows))
    (R : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (hy : ∀ (k : Fin 3) (j mv e : ℕ) (m : Fin 9), m.val = mv → Link.Cell k e j m → ¬ proj k (e+1) j m →
      ∀ hi : j < 44, ∀ y : _root_.Alias29.Digest.Ticket,
        ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j (e + 1) hi g ≤ R k j mv e)
    (hc : ∀ (k : Fin 3) (j mv e e' : ℕ) (m : Fin 9), m.val = mv → Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.Cell k e' j m → ¬ proj k (e'+1) j m → loadAt j e = loadAt j e' →
      Link.cellWeight k e j * (Short2755.Primary.RootGame.Alias29.Load.unitCap k * R k j mv e) * (1025 * 1024) ≤
        ((EndTable.endTicks k.val (e'+1) j m.val - 1 : ℕ) : ℚ)) :
    Link.EndpointPriced :=
  endpointPriced_of_ceilings a R hy hc fun k j mv e m _ hce _ => one_le_endTicks_of_cell hce (row_stored_of_cell hce)

#print axioms endpointPriced_of_ceilings_final

end Uniform2754.PriceBridge
