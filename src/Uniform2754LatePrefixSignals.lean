import Mathlib.Tactic.Tauto
import Uniform2754LatePrefixFlags

/-! Interpret flags as existential witnesses. A new discount is legal
only on dates t ≥ last − 8 and only in an unflagged block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
variable {r : Row} {s : State} {t : ℕ} {E W : ℕ → Prop}

def Signals (r : Row) (t : ℕ) (s : State) (E W : ℕ → Prop) :=
  ∀ i, s.flags.testBit i = true ↔ ∃ u, r.start ≤ u ∧ u < t ∧ slot r u = i ∧
    (E u ∨ (r.block ≤ u ∧ W u))

theorem signals_zero (r : Row) (s : State) (empty : s.flags = 0) (E W : ℕ → Prop) :
    Signals r 0 s E W := by simp [Signals,empty]

theorem Signals.reset (h : Signals r t s E W) : Signals r t (s.reset r t) E W := by
  intro i
  have eq : (s.reset r t).flags = s.flags := by unfold State.reset; split <;> rfl
  rw [eq]
  exact h i

theorem Signals.advance (h : Signals r t s E W) (m : Marks) (v : Move)
    (extra : v.extra = true ↔ E t)
    (work : v.extra = true ∨ s.center ≠ 0 ∨ v.fresh = true ↔ W t) :
    Signals r (t+1) (target r t s m v) E W := by
  intro i
  rw [flag_update,h]
  have now : signal r t s v ↔ r.start ≤ t ∧ (E t ∨ (r.block ≤ t ∧ W t)) := by
    simp only [signal,←work,←extra]
    tauto
  rw [now]
  constructor
  · rintro (⟨u,lo,lt,eq,w⟩|⟨⟨lo,w⟩,eq⟩)
    · exact ⟨u,lo,by omega,eq,w⟩
    · exact ⟨t,lo,by omega,eq,w⟩
  · rintro ⟨u,lo,lt,eq,w⟩
    by_cases e : u = t
    · subst u; exact .inr ⟨⟨lo,w⟩,eq⟩
    · exact .inl ⟨u,lo,by omega,eq,w⟩

theorem rebate_spec (r : Row) (t : ℕ) (s : State) :
    rebate r t s = true ↔ r.last ≤ t+8 ∧ s.flags.testBit (slot r t) = false := by
  simp only [rebate,flag,slot,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  apply and_congr Iff.rfl
  generalize (t+12-r.block)/4 = i
  constructor
  · intro eq
    have z := congrArg (fun x : ℕ => x.testBit i) eq
    simpa using z
  · intro e
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : i = j
    · subst j; simp [e]
    · simp [h]

theorem Signals.disjoint (h : Signals r t s E W) (le : t ≤ r.last)
    (discount : rebate r t s = true) {u : ℕ} (old : u < t)
    (late : r.last ≤ u+8) (extra : E u) : u / 4 ≠ t / 4 := by
  intro same
  obtain ⟨lt,no⟩ := (rebate_spec _ _ _).mp discount
  have start := (slot_late r le lt).1
  have past := (slot_late r (old.le.trans le) late).1
  have flag := (h _).mpr ⟨u,past,old,(slot_eq r past start).mpr same,.inl extra⟩
  rw [no] at flag
  contradiction

#print axioms Signals.advance
#print axioms Signals.disjoint
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
