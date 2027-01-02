import Uniform2752InteriorBandSieveMinimalSparse

/-! The exact `minimal()` counts with last age `z1 = 5`, materialized via
`eval% buildMinimalAll 5`, and checked against the dense root numbers. -/

namespace Uniform2752InteriorBandSieveMinimalTable5
open Uniform2752InteriorBandSieveMinimal Uniform2752InteriorBandSieveMinimalSparse
set_option maxRecDepth 200000
set_option maxHeartbeats 0

open scoped FastLit in
private def allTabs : List (List (Nat × Nat)) := eval% buildMinimalAll 5

def tab (a1 e : Nat) : List (Nat × Nat) :=
  if a1 < 7 ∧ e < 3 then allTabs.getD (3 * a1 + e) [] else []

theorem tab_ok : ∀ a1 < 7, ∀ e < 3, WF 100000 (tab a1 e) = true ∧ pick e (rootTri 5 a1) = encT (tab a1 e) := by
  decide +kernel

end Uniform2752InteriorBandSieveMinimalTable5
