import Uniform2754OutsideTripleOverlapVisit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Contacts Batch Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000
variable {k : Fin 3} {j t n : ℕ} {r x y : Ticket} {a : Bucket n} {i : Fin n}

/-- A single witness for Direct. Sending the sibling has a rank check.
Arriving at the sibling does not. -/
def DirectBy (k : Fin 3) (t : ℕ) (r x : Ticket) : Prop :=
  (Event.path k x).site (t+1) = Sibling (Event.path k r) t ∨
    (Alias29.step ((Event.path k x).site t) (!((Event.path k x).dir t)) =
      Sibling (Event.path k r) t ∧ Event.digits r t ≤ Event.digits x t)

theorem witnessIff (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n) :
    Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t ↔
      ∃ i, DirectBy k t r (a i) := by
  unfold Direct Visited GoodSend
  rw [← exists_or]
  rfl

theorem byStable (h : Bridge.Visit k t x y) (eq : (draw k x).2 = (draw k y).2) :
    DirectBy k t r x ↔ DirectBy k t r y := by
  unfold DirectBy
  rw [h.1,h.2.1,h.2.2,Bridge.digits eq]

theorem byUsed (direct : DirectBy k t r (a i))
    (off : (Event.path k (a i)).site t ≠ (Event.path k r).site t) :
    Used (Event.tapes k a) (Event.path k r) t i := by
  refine ⟨off,?_⟩
  rcases direct with v|s
  · unfold Sibling at v
    cases h : (Event.path k r).dir t
    · rw [h] at v
      exact Or.inr (Or.inl v)
    rw [h] at v
    exact Or.inl v
  exact Or.inr (Or.inr s.1)

theorem directSplit (deep : deepAt j k n a r) (lt : t < j) :
    repair t k n a r ∨ ∃ i, DirectBy k t r (a i) ∧
      (Used (Event.tapes k a) (Event.path k r) t i ∨
        (Event.path k (a i)).site t = (Event.path k r).site t) := by
  by_cases d : Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t
  · obtain ⟨i,e⟩ := (witnessIff k t r a).mp d
    exact Or.inr ⟨i,e,or_iff_not_imp_right.mpr (byUsed e)⟩
  exact Or.inl ⟨deep.1.1 _ (lt.trans deep.2.1),d⟩

theorem directOff (deep : deepAt j k n a r) (lt : t < j)
    (off : ∀ i,(Event.path k (a i)).site t ≠ (Event.path k r).site t) :
    repair t k n a r ∨ ∃ i, DirectBy k t r (a i) ∧
      Used (Event.tapes k a) (Event.path k r) t i := by
  rcases directSplit deep lt with h|⟨i,d,_⟩
  · exact Or.inl h
  exact Or.inr ⟨i,d,byUsed d (off i)⟩

#print axioms directSplit
#print axioms directOff
#print axioms byStable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
