import Uniform2754IncompleteSidePair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward

variable {α : Type} {D : Cover.Band Spot} {tiles : Finset Spot} {g stop : ℤ}
  {K J : Spot → (α → ℚ) → α → ℚ} {last : α → ℚ} {arc : ℤ → Spot → α → ℚ}

theorem StateTable.weakenKernel (T : StateTable D tiles g stop K last arc)
    (le : ∀ z ∈ tiles, D.right z ≤ stop → ∀ v : α → ℚ, (∀ a, 0 ≤ v a) → J z v ≤ K z v) :
    StateTable D tiles g stop J last arc := by
  refine ⟨T.terminal,T.nonneg,?_⟩
  intro r lo lt z hz s
  obtain ⟨mem,live⟩ := mem_filter.mp hz
  have adv : r < D.right z := live.2.2
  have cap : D.right z ≤ stop := live.1.2
  refine le_trans (le z mem cap _ ?_ s) (T.covers r lo lt z hz s)
  intro a
  unfold priceAtState
  split
  · exact T.terminal a
  rename_i ne
  exact sum_nonneg fun u hu => T.nonneg _ (lo.trans adv.le) (lt_of_le_of_ne cap ne)
    u (mem_filter.mp hu).1 a

def SidePair (L : ℕ) (y : ℤ) (A B : Spot → (α → ℚ) → α → ℚ)
    (f : α → ℚ) (s : α) (v : ℚ) :=
  ∃ (right left : ℤ → Spot → α → ℚ) (middle : α → ℚ),
    StateTable (intervals.flip 2048) (slotsHere 1 11) L (2048-y-L) B f right ∧
    priceAtState (intervals.flip 2048) (slotsHere 1 11) L (2048-y-L) f right 0 0 ≤ middle ∧
    StateTable intervals (slotsHere 1 11) ((L:ℤ)-1) y A middle left ∧
    priceAtState intervals (slotsHere 1 11) ((L:ℤ)-1) y middle left 0 0 s ≤ v

theorem SidePair.lower {L : ℕ} {y : ℤ} {s : α} {v : ℚ}
    {A B : Spot → (α → ℚ) → α → ℚ} (T : SidePair L y A B last s v)
    (left : ∀ z ∈ slotsHere 1 11, intervals.right z ≤ y →
      ∀ u : α → ℚ, (∀ a, 0 ≤ u a) → K z u ≤ A z u)
    (right : ∀ z ∈ slotsHere 1 11, (intervals.flip 2048).right z ≤ 2048-y-L →
      ∀ u : α → ℚ, (∀ a, 0 ≤ u a) → K z u ≤ B z u) :
    PairPrice L y K last s v := by
  obtain ⟨r,l,m,h₁,h₂,h₃,h₄⟩ := T
  exact ⟨r,l,m,h₁.weakenKernel right,h₂,h₃.weakenKernel left,h₄⟩

#print axioms SidePair.lower
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
