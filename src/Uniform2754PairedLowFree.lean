import Uniform2754PairedLowSelect
set_option autoImplicit false

/- The layer without a column table or wide bound. `layer q B C V` is `memo (directOrWide (retained C) (packed q B C V))`
and `packed q B C V` takes the same values as `B` once `test` and `wideTest` hold, so the layer needs from the
table only the retention predicate. -/
namespace Alias29.PairLite.Tape.P1.Free

def layerFree (K : PickRow) (B : Rates) : Rates := memo (directOrWide K B)

end Alias29.PairLite.Tape.P1.Free
