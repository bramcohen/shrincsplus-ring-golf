import AggregateReplay2752

namespace Uniform2752InteriorBandSieveAggData4
open Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveMinimalLookup Uniform2752InteriorBandSievePacked
set_option maxRecDepth 100000
set_option maxHeartbeats 120000000

private def computed : List (List (Nat × Nat)) := (eval% replayAggregate 4)
def tab := Uniform2752InteriorBandSieveMinimal.select3 3 computed

theorem tab_ok : ∀ e < 3, ∀ eta' < 3, Desc 4386 (tab e eta') = true ∧ (tab e eta').all (fun x => decide (x.2 < 2 ^ 50)) = true ∧
    (∀ a1 < 7, (minTab 4 a1 e).all (fun x => decide (x.2 < 2 ^ 34)) = true) ∧
    encB 72 12 (tab e eta') = ((List.range 7).map fun a1 => if eta a1 4 = eta' then fee a1 4 * encB 72 12 (minTab 4 a1 e) else 0).sum := by
  decide +kernel

#print axioms tab_ok
end Uniform2752InteriorBandSieveAggData4
