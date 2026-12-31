import Uniform2752InteriorBandSieveMinimalLookup
import Uniform2752InteriorBandSieveBinsRef
import Uniform2752InteriorBandSievePacked

namespace Uniform2752InteriorBandSieveMinimalLookup
open Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSievePacked

def aggregateRows (z e h : Nat) : List (Nat × Nat) :=
  Uniform2752InteriorBandSieveMinimal.sparseRoot 4386
    (((List.range 7).map fun a =>
      if eta a z = h then fee a z * encB 72 12 (minTab z a e) else 0).sum)

def replayAggregate (z : Nat) : List (List (Nat × Nat)) :=
  (List.range 3).flatMap fun e => (List.range 3).map fun h => aggregateRows z e h

end Uniform2752InteriorBandSieveMinimalLookup
