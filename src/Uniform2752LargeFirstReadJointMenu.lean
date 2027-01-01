import Uniform2752LargeFirstReadAssignmentSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y : Type} [DecidableEq X] [Fintype X]

/-- Interface to the bound with named outgoing heads in
RetainedContact2752 §6. Each injection uses a selected tail at most once. -/
def namedHeads (D : Finset Y) (site : Y → Finset X) (fee : Y → ℚ)
    (p : X → ℚ) (e : X → X → ℚ) (H : ℚ) (inc : X → ℚ) :=
  ∀ S : Finset X, (∑ y ∈ D, fee y * plain p (site y) * assignCost e S (site y)) ≤
    H * ∏ z ∈ S, inc z

theorem simultaneous_of_named (v : Root X)
    (D : Finset Y) (site : Y → Finset X) (fee : Y → ℚ) (p inc : X → ℚ)
    (coeff : ∀ U, v.coeff U = menuCoefficient D site fee U)
    (hn : ∀ y ∈ D, 0 ≤ fee y) (hp : ∀ x, 0 ≤ p x)
    (estimate : namedHeads D site fee p v.edge v.H inc) :
    v.simultaneous p inc := by
  intro R T _
  rw [funext coeff]
  exact (assignments_le D site fee p v.edge hn hp v.hd R T).trans (estimate (R \ T))

#print axioms simultaneous_of_named
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
