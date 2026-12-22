import Uniform2754IncompleteSideBlock

namespace Uniform2754.SideEval

/-- A checked scalar price and the parameters needed by generatedChoice. -/
structure Key (m L h c : Nat) where
  price : Nat
  bits : Nat
  amount : Nat
  positive : 0 < price
  length : 1 ≤ L
  width : L*2^h ≤ 2048
  bound : block m L h c price (2^bits) 0 (2049-L) ≤ amount

#print axioms Key
end Uniform2754.SideEval
