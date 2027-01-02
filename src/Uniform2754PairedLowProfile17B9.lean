import Uniform2754PairedLowProfile17B7

namespace Alias29.PairLite.Tape.P1.Compact.Profile17B9
open FastRows
set_option autoImplicit false

def low : Table := fun k d i => (capital registered 16 9 k d false i, slab registered 16 9 k d false i)
def wide : Table := fun k d i => (capital registered 16 9 k d true i, slab registered 16 9 k d true i)
def high : Table := fun k d i =>
  if k < 6 ∧ 8 ≤ d ∧ k+d ≤ 17 then ProfileSeeds.entry 9 k d i else (0,0)

def data : Data := ⟨low, high, wide⟩

end Alias29.PairLite.Tape.P1.Compact.Profile17B9
