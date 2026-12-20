import Uniform2754IncompleteWaveMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (SPoly Weight marks shape classes)
open _root_.Uniform2754.IncompleteSlots.Policy (Stock width orderedClasses)

/-- The plan depends on the slot parameters alone. The list of actual
available counts enters only when evaluating its coverage. -/
theorem marksPlan (capf : ℕ → ℕ → ℕ → ℕ) (pen : ℚ≥0) (inner : Bool)
    (i t q p : ℕ) (P : SPoly) (chosen : _root_.Uniform2754.IncompleteSlots.marks capf pen inner i t q p = some P) :
    let z := _root_.Uniform2754.IncompleteSlots.shape capf inner i t q p
    ∃ u : Plan, u.price = P ∧ ∀ s : Stock,
      s.map Prod.fst = classes inner i z.1 z.2.2 →
      _root_.Uniform2754.IncompleteSlots.Policy.names s ≤ q →
      z.2.1 ≤ (width s : ℤ) → 1 ≤ u.mass (s.map Prod.snd) := by
  intro z
  have limit : z.1 ≤ 8 := by
    simp only [z,_root_.Uniform2754.IncompleteSlots.shape]
    split_ifs <;> simp
  refine ⟨plan pen (classes inner i z.1 z.2.2) z.2.1 q,?_,?_⟩
  · rw [planPrice]
    simp only [_root_.Uniform2754.IncompleteSlots.marks] at chosen
    split_ifs at chosen
    exact Option.some.inj chosen
  intro s layout budget enough
  have order := orderedClasses inner i _ z.2.2 limit
  rw [←layout,List.pairwise_map] at order
  rw [←layout]
  exact (planAccept pen s z.2.1 q order budget enough).mass

#print axioms marksPlan
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
