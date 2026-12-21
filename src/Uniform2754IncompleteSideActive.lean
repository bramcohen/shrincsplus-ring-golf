import Uniform2754IncompleteSideLane
namespace Uniform2754.SideEval.Wide.Lane
variable {p : Lane} {r : Nat} {s : Frame}

def nextLive (p : Lane) (r : Nat) (s : Frame) :=
  insertEnd (r+1) (prices (p.cost (r+1)) s.1 p.seed) (trim (r+p.gap) s.2.1)

theorem insertLength (b : Nat) (v : Items) (xs : Live) :
    (insertEnd b v xs).length = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨x,z⟩ := u
    rw [insertEnd,bleIf]
    split <;> simp [ih]

theorem trimLength (a : Nat) (xs : Live) : (trim a xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons u xs ih =>
    obtain ⟨x,z⟩ := u
    rw [trim,bleIf]
    split
    · exact Nat.le_refl _
    exact Nat.le.step ih

theorem nextActive (ok : p.Valid) (hr : r < p.last) (h : p.Ready (r+1) s) :
    p.Active r (p.nextLive r s) := by
  have t := h.active
  unfold nextLive
  constructor
  · exact orderedInsert _ _ _ (orderedTrim _ _ t.sorted)
  · rw [insertLength]
    have := trimLength (r+p.gap) s.2.1
    have := t.len
    omega
  · intro u hu q
    rcases (memInsert _ _ _ _).mp hu with rfl | hu
    · dsimp only
      rw [lookupPrices _ h.sorted]
      exact ok.size _ (by omega) hr _ (h.fits _)
    exact t.limited u ((inTrim _ _ _ t.sorted).mp hu).1 q
  · intro b lo hi reach
    by_cases e : b = r+1
    · subst b
      refine ⟨_,(memInsert _ _ _ _).mpr (Or.inl rfl),?_⟩
      intro q req
      rw [lookupPrices _ h.sorted]
      exact ok.covers _ (by omega) hi _ (h.fits _) _
        (h.covers hi _ (lowerQuery q req))
    obtain ⟨z,hz,pay⟩ := t.found b (by omega) hi (by omega)
    exact ⟨z,(memInsert _ _ _ _).mpr (Or.inr
      ((inTrim _ _ _ t.sorted).mpr ⟨hz,reach⟩)),pay⟩

#print axioms nextActive
end Uniform2754.SideEval.Wide.Lane
