import Uniform2754OrderedMenuOfCoverage
/-!
UNTESTED (not built by the author), and it may FAIL if a stored row is missing.

Piece (59): every `Link.Cell` has its row stored in the archived end table.

A `Link.Cell k e j m` is a fine cell (`AtBy fineDest k e`, date `26 <= j < 32`) or a coarse cell (`AtBy HighSource.dest k e`, date
`32 <= j < 36`), and `AtBy D k e` is `exists i < 98, Active k (i+1) /\ D k (i+1) = e`.  So the stored-row fact reduces to two
bounded checks per width, in the pattern of `SizeCoverageAt` (`decide +kernel`):

* `FineRows k`: for `i < 98`, `Active k (i+1)`, dates `26 <= j < 32`: `endRow k (fineDest k (i+1) + 1) j <> []`;
* `CoarseRows k`: for `i < 98`, `Active k (i+1)`, dates `32 <= j < 36`: `endRow k (HighSource.dest k (i+1) + 1) j <> []`;
* `row_stored_of_cell`: `Link.Cell k e j m -> endRow k.val (e+1) j <> []`.

This discharges the `hrow` input of `OrderedEndTicksFloor.one_le_endTicks_of_cell` and of `OrderedCeilingsFinal`.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

def FineRows (k : Fin 3) : Prop :=
  ∀ i < 98, Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Active k (i + 1) →
    ∀ j < 32, 26 ≤ j → EndTable.endRow k.val (fineDest k (i + 1) + 1) j ≠ []

def CoarseRows (k : Fin 3) : Prop :=
  ∀ i < 98, Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Active k (i + 1) →
    ∀ j < 36, 32 ≤ j →
      EndTable.endRow k.val (Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.dest k (i + 1) + 1) j ≠ []

instance (k : Fin 3) : Decidable (FineRows k) := by unfold FineRows; infer_instance
instance (k : Fin 3) : Decidable (CoarseRows k) := by unfold CoarseRows; infer_instance

theorem fineRows_0 : FineRows 0 := by decide +kernel
theorem fineRows_1 : FineRows 1 := by decide +kernel
theorem fineRows_2 : FineRows 2 := by decide +kernel
theorem coarseRows_0 : CoarseRows 0 := by decide +kernel
theorem coarseRows_1 : CoarseRows 1 := by decide +kernel
theorem coarseRows_2 : CoarseRows 2 := by decide +kernel

theorem fineRows_all (k : Fin 3) : FineRows k := by
  fin_cases k
  · exact fineRows_0
  · exact fineRows_1
  · exact fineRows_2

theorem coarseRows_all (k : Fin 3) : CoarseRows k := by
  fin_cases k
  · exact coarseRows_0
  · exact coarseRows_1
  · exact coarseRows_2

theorem row_stored_of_cell {k : Fin 3} {e j : ℕ} {m : Fin 9} (h : Link.Cell k e j m) :
    EndTable.endRow k.val (e + 1) j ≠ [] := by
  obtain ⟨h1, _⟩ := h
  rcases h1 with ⟨⟨i, hi, act, hd⟩, a, b⟩ | ⟨⟨i, hi, act, hd⟩, a, b⟩
  · subst hd
    exact fineRows_all k i hi act j b a
  · subst hd
    exact coarseRows_all k i hi act j b a

#print axioms row_stored_of_cell

end Uniform2754.PriceBridge
