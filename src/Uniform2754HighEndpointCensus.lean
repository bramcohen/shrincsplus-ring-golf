import Uniform2753WideMoments
/-! The endpoint analogue of `momentTest` (danieljperry-c1, D1 endpoints).

`Uniform2753WideMoments.momentTest` turns a census moment bound into `tested` at the start dates
`j < 26`, where the horizon is always 11.  Endpoint dates `j = 26..43` use `h = span j`, which is
11 only through `j = 34` and then falls to `45 - j`; `censusAll` holds at every one of them, so
the same wrapper works once the horizon is kept symbolic.

This file cannot be checked on a 15 GiB host: `Uniform2753WideMoments` imports
`Uniform2754ChainRepairPhysicalBill`, whose closure contains `Uniform2754ChainRepairRow802`,
`805`, `814`, `822`, `831` and `840`, each of which is killed for memory at about 12 to 13 GiB
even when run alone single-threaded. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset Cover Paired Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

namespace OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount

/-- Every endpoint date admits `censusAll`'s side conditions at `h = span j`. -/
theorem endSpan {j : ℕ} (lo : 26 ≤ j) (hi : j < 44) :
    2 ≤ span j ∧ span j ≤ 11 ∧ j + span j ≤ 46 := by
  unfold span
  omega

/-- `momentTest` at the endpoint dates: a census moment bound prices one complete class. -/
theorem endMomentTest {k : Fin 3} {n j : ℕ} (hn : 0 < n) (lo : 26 ≤ j) (hj : j < 44)
    (c : Fin 9) (M : ℕ → ℚ)
    (bound : ∀ d ≤ n, Full.total (Full.grid n) (Full.census k hn hj) k n j d ≤ M d) :
    tested k n j hj c (Full.wideBill n j (span j) c M) := by
  obtain ⟨two, eleven, last⟩ := endSpan lo hj
  exact Or.inr (Full.censusAll (h := span j) k hn hj eleven two last c M bound)

/-- The same statement with the horizon written out, for the dates where it is 11. -/
theorem endMomentTest' {k : Fin 3} {n j : ℕ} (hn : 0 < n) (lo : 26 ≤ j) (hj : j ≤ 34)
    (c : Fin 9) (M : ℕ → ℚ)
    (bound : ∀ d ≤ n, Full.total (Full.grid n) (Full.census k hn (by omega : j < 44)) k n j d ≤ M d) :
    tested k n j (by omega) c (Full.wideBill n j 11 c M) := by
  have hs : span j = 11 := min_eq_left (by omega : 11 ≤ 45 - j)
  have h := endMomentTest hn lo (by omega : j < 44) c M bound
  rwa [hs] at h

#print axioms endSpan
#print axioms endMomentTest
#print axioms endMomentTest'
end OrbitLimits.Suffix.AnyCut.Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
