import AggregateReplay2752

/-! `minimal()` times `fee` for last age `z1 = 6`, by least age and missing
endpoints, as sparse tables over `m·129 + g`, with the check that they pack to
the fee-weighted sum of the minimal tables. -/

namespace Uniform2752InteriorBandSieveAggData6
open Uniform2752InteriorBandSieveBinsRef Uniform2752InteriorBandSieveMinimalLookup Uniform2752InteriorBandSievePacked
set_option maxRecDepth 100000
set_option maxHeartbeats 120000000

def d00 : List (Nat × Nat) := (eval% aggregateRows 6 0 0)
def d01 : List (Nat × Nat) := (eval% aggregateRows 6 0 1)
def d02 : List (Nat × Nat) := (eval% aggregateRows 6 0 2)
def d10 : List (Nat × Nat) := (eval% aggregateRows 6 1 0)
def d11 : List (Nat × Nat) := (eval% aggregateRows 6 1 1)
def d12 : List (Nat × Nat) := (eval% aggregateRows 6 1 2)
def d20 : List (Nat × Nat) := (eval% aggregateRows 6 2 0)
def d21 : List (Nat × Nat) := (eval% aggregateRows 6 2 1)
def d22 : List (Nat × Nat) := (eval% aggregateRows 6 2 2)

def tab : Nat → Nat → List (Nat × Nat)
  | 0, 0 => d00
  | 0, 1 => d01
  | 0, 2 => d02
  | 1, 0 => d10
  | 1, 1 => d11
  | 1, 2 => d12
  | 2, 0 => d20
  | 2, 1 => d21
  | 2, 2 => d22
  | _, _ => []

theorem tab_ok : ∀ e < 3, ∀ eta' < 3, Desc 4386 (tab e eta') = true ∧ (tab e eta').all (fun x => decide (x.2 < 2 ^ 50)) = true ∧
    (∀ a1 < 7, (minTab 6 a1 e).all (fun x => decide (x.2 < 2 ^ 34)) = true) ∧
    encB 72 12 (tab e eta') = ((List.range 7).map fun a1 => if eta a1 6 = eta' then fee a1 6 * encB 72 12 (minTab 6 a1 e) else 0).sum := by
  decide +kernel

#print axioms tab_ok
end Uniform2752InteriorBandSieveAggData6
