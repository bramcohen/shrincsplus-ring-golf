import Uniform2754IncompleteWaveStock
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
open _root_.Uniform2754.IncompleteSlots (SPoly)

abbrev demand := _root_.Uniform2754.IncompleteSlots.marks

def CentralReady (c : Capacity) (pen : ℚ≥0) (good : Bool) (i t q p : ℕ)
    (fit : Fits n) (A : Finset (Fin n)) (k : Finset (Fin n) → ℚ≥0) : Prop :=
  ∃ X ⊆ A, fit (.central i false t) X ∧
    if good ∧ i < 4 ∧ demand c pen true i t q p ≠ none then
      Stocked c true i t q p fit (A \ X) (fun Y => k (X ∪ Y)) ∨
      ∃ Y ⊆ A \ X, fit (.central i true t) Y ∧ 1 ≤ k (X ∪ Y)
    else 1 ≤ k X

def SlotReady (c : Capacity) (pen : ℚ≥0) (good : Bool) (i t q p : ℕ)
    (fit : Fits n) (A : Finset (Fin n)) (k : Finset (Fin n) → ℚ≥0) : Prop :=
  if demand c pen false i t q p = none then 1 ≤ k ∅
  else Stocked c false i t q p fit A k ∨ CentralReady c pen good i t q p fit A k

theorem SlotReady.draw {c : Capacity} {pen : ℚ≥0} {good : Bool} {i t q p : ℕ}
    {fit : Fits n} {A : Finset (Fin n)} {k : Finset (Fin n) → ℚ≥0}
    (h : SlotReady c pen good i t q p fit A k) :
    1 ≤ (slotScheme c pen good i t q p).draw fit A k := by
  unfold SlotReady demand at h
  unfold slotScheme
  cases e : _root_.Uniform2754.IncompleteSlots.marks c pen false i t q p with
  | none => simpa [e,Scheme.draw] using h
  | some P =>
    simp only [e,reduceCtorEq,↓reduceIte] at h
    rcases h with s | ⟨X,sub,ok,next⟩
    · have b := s.draw pen
      by_cases g : good ∧ i < 4
      · simp only [if_pos g]
        cases _root_.Uniform2754.IncompleteSlots.marks c pen true i t q p <;>
          rw [Scheme.draw] <;> exact b.trans le_self_add
      simp only [if_neg g,Scheme.draw]
      exact b.trans le_self_add
    by_cases g : good ∧ i < 4
    · simp only [if_pos g]
      cases u : _root_.Uniform2754.IncompleteSlots.marks c pen true i t q p with
      | none =>
        simp [demand,u] at next
        rw [Scheme.draw]
        exact (next.trans (testDraw fit _ _ _ k sub ok)).trans le_add_self
      | some Q =>
        simp only [demand,u,g.1,g.2,ne_eq,reduceCtorEq,not_false_eq_true,and_self,↓reduceIte] at next
        rw [Scheme.draw]
        refine le_trans ?_ le_add_self
        rw [Scheme.draw]
        refine le_trans ?_ (testDraw fit _ _ _ _ sub ok)
        rw [Scheme.draw]
        rcases next with s | ⟨Y,ys,hy,cont⟩
        · exact (s.draw pen).trans le_self_add
        exact (cont.trans (testDraw fit _ _ Y (fun Z => k (X ∪ Z)) ys hy)).trans le_add_self
    rw [if_neg g]
    rw [if_neg (fun h => g ⟨h.1,h.2.1⟩)] at next
    rw [Scheme.draw]
    exact (next.trans (testDraw fit _ _ _ k sub ok)).trans le_add_self

#print axioms SlotReady.draw
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
