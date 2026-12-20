import Uniform2754LatePrefixSignals

/-! Terminal interpretation of the flags. An earlier flag records that
there was an extra, even if its lane was subsequently reactivated. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
variable {r : Row} {s : State} {E W : ℕ → Prop}

theorem Signals.older (h : Signals r (r.last+1) s E W) (lo : 12 ≤ r.last)
    {i : ℕ} (hi : i < 3) (included : i = 0 → r.last%4 < 2) :
    s.flags.testBit i = true ↔
      ∃ u, r.block - 4*(3-i) ≤ u ∧ u < r.block - 4*(2-i) ∧ E u := by
  rw [h]
  have bounds (u : ℕ) : r.start ≤ u ∧ u < r.last+1 ∧ slot r u = i ↔
      r.block - 4*(3-i) ≤ u ∧ u < r.block - 4*(2-i) := by
    unfold slot Row.start Row.block
    split <;> omega
  constructor
  · rintro ⟨u,st,lt,eq,e⟩
    obtain ⟨a,b⟩ := (bounds u).mp ⟨st,lt,eq⟩
    exact ⟨u,a,b,e.resolve_right (fun w => by have := w.1; omega)⟩
  · rintro ⟨u,a,b,e⟩
    obtain ⟨st,lt,eq⟩ := (bounds u).mpr ⟨a,b⟩
    exact ⟨u,st,lt,eq,.inl e⟩

theorem Signals.current (h : Signals r (r.last+1) s E W) (sub : ∀ u, E u → W u) :
    s.flags.testBit 3 = true ↔ ∃ u, r.block ≤ u ∧ u ≤ r.last ∧ W u := by
  rw [h]
  constructor
  · rintro ⟨u,st,lt,eq,e⟩
    have le : r.block ≤ u := by unfold slot at eq; omega
    exact ⟨u,le,by omega,e.elim (sub u) And.right⟩
  · rintro ⟨u,le,lt,w⟩
    have late : r.last ≤ u+8 := by unfold Row.block at le; omega
    obtain ⟨st,eq,_⟩ := slot_late r lt late
    exact ⟨u,st,by omega,eq.mpr le,.inr ⟨le,w⟩⟩

#print axioms Signals.current
#print axioms Signals.older
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
