import Uniform2754PairedLowProfile17B7

namespace Alias29.PairLite.Tape.P1.Compact.Profile28B7
open FastRows
set_option autoImplicit false

def low : Table := fun k d i => (capital registered 16 7 k d false i, slab registered 16 7 k d false i)
def wide : Table := fun k d i => (capital registered 16 7 k d true i, slab registered 16 7 k d true i)
def high : Table := fun k d i =>
  if k < 6 ∧ 18 ≤ k+d ∧ k+d ≤ 28 then ProfileSeeds.entry 7 k d i else (0,0)

def data : Data :=
  ⟨fun k d i => if d < 8 then Profile17B7.data.low k d i else low k d i,
   fun k d i => if k+d ≤ 17 then Profile17B7.data.high k d i else high k d i,
   fun k d i => if k+d ≤ 17 then Profile17B7.data.broad k d i else wide k d i⟩

end Alias29.PairLite.Tape.P1.Compact.Profile28B7
