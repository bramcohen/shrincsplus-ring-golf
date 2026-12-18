import Alias29ContactsReturn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {H : Type} {p : Tapes H} {w : Path} {t : ℕ} {h : H}
def Parent (p : Tapes H) (w : Path) (t : ℕ) (h : H) (b : Bool) :=
  p.pos h (t+1) ≠ Sibling w t ∧ Pair (p.pos h (t+1)) (step (Sibling w t) b)

theorem pair {u : H → ℕ → ℕ} {v : ℕ → ℕ}
    (miss : ¬Direct p w u v t) (imm : Immediate p w t) :
    ∃ a b, a≠b ∧ Parent p w t a (w.dir t) ∧ Parent p w t b (!(w.dir t)) := by
  obtain ⟨a,b,ne,_,_,l,r⟩ := immediateLabels p w miss imm
  exact ⟨a,b,ne,⟨fun e => miss (Or.inl ⟨a,e⟩),l⟩,fun e => miss (Or.inl ⟨b,e⟩),r⟩

private theorem offset {b : Bool} (e : Parent p w t h b) :
    Geometry.same (1025-2*(w.dir t).toNat+(b.toNat:ℤ))
      ((p.pos h (t+1)).val-(w.site (t+1)).val : ℤ) := by
  have d := alternativePair p w e.1 e.2
  have s : Geometry.same (Sibling w t).val ((w.site (t+1)).val + (1:ℤ)-2*(w.dir t).toNat) := by
    rw [w.follows]
    unfold Sibling
    cases k : w.dir t <;> simp [Geometry.same,step]
    omega
  unfold Geometry.same at *
  omega

/-- Only the parent indexed by the previous target turn can be an ordinary
alias. Its shared child has the opposite target-side index. -/
theorem share (e : Parent p w t h (w.dir t)) (b c : Bool) :
    step (p.pos h (t+1)) b = step (w.site (t+1)) c ↔ b=w.dir t ∧ c= !(w.dir t) := by
  have a := offset e
  cases u : w.dir t <;> rw [u] at a <;> cases b <;> cases c <;>
    simp [Geometry.same,step,Fin.ext_iff] at a ⊢ <;> omega

theorem nearRole (e : Parent p w t h (w.dir t)) :
    (p.pos h (t+1+1)=Sibling w (t+1) ↔ p.dir h (t+1)=w.dir t ∧ w.dir (t+1)=w.dir t) ∧
    (step (p.pos h (t+1)) (!(p.dir h (t+1)))=Sibling w (t+1) ↔
      p.dir h (t+1)= !(w.dir t) ∧ w.dir (t+1)=w.dir t) ∧
    (p.pos h (t+1+1)=w.site (t+1+1) ↔ p.dir h (t+1)=w.dir t ∧ w.dir (t+1)= !(w.dir t)) := by
  rw [p.follows,Sibling,share e,share e,w.follows (t+1),share e]
  cases w.dir t <;> cases w.dir (t+1) <;> cases p.dir h (t+1) <;> decide

theorem outerSilent (e : Parent p w t h (!(w.dir t))) :
    ¬AliasSite (p.pos h (t+1)) (w.site (t+1)) := by
  have a := offset e
  unfold AliasSite Geometry.same at *
  cases u : w.dir t <;> rw [u] at a <;> simp at a <;> omega

theorem simultaneous {b : Bool} (e : Parent p w t h b) (used : Used p w (t+1) h) :
    b=w.dir t := by
  by_contra n
  rw [show b= !(w.dir t) by cases b <;> cases e : w.dir t <;> simp_all] at e
  exact outerSilent e (usedAlias p w used)

theorem outerGap (e : Parent p w t h (!(w.dir t))) :
    ∃ z : ℤ, Geometry.same z ((p.pos h (t+1+1)).val-(w.site (t+1+1)).val : ℤ) ∧
      (2 ≤ z ∧ z ≤ 4 ∨ -4 ≤ z ∧ z ≤ -2) ∧
      (w.dir (t+1) ≠ w.dir t → -3 ≤ z ∧ z ≤ 3) := by
  have a := gapStep p w (offset e)
  let z : ℤ := (if w.dir t then -3 else 3) + (p.dir h (t+1)).toNat - (w.dir (t+1)).toNat
  refine ⟨z,?_,?_⟩
  · unfold z
    cases u : w.dir t <;> rw [u] at a <;> simp [Geometry.same] at a ⊢ <;> omega
  unfold z
  cases w.dir t <;> cases w.dir (t+1) <;> cases p.dir h (t+1) <;> decide

theorem outerAge {s : ℕ} (e : Parent p w t h (!(w.dir t)))
    (later : Used p w (t+1+s) h) : 9 ≤ s ∧ (w.dir (t+1) ≠ w.dir t → 10 ≤ s) := by
  cases s with
  | zero => exact (outerSilent e (usedAlias p w later)).elim
  | succ s =>
    obtain ⟨z,a,b,c⟩ := outerGap e
    have g := physicalGap p w (t+2) s h a
    rw [show t+2+s=t+1+(s+1) by omega] at g
    have aliasE := usedAlias p w later
    constructor
    · by_contra! small
      obtain ⟨y,k,l,u,_⟩ := gapBound g (by omega : -4 ≤ z) (by omega : z ≤ 4)
      have d := size_mono (show s ≤ 7 by omega)
      change size s ≤ 128 at d
      exact aliasSeparated aliasE k (by omega) (by omega)
    intro ne
    by_contra! small
    obtain ⟨y,k,l,u,_⟩ := gapBound g (c ne).1 (c ne).2
    have d := size_mono (show s ≤ 8 by omega)
    change size s ≤ 256 at d
    exact aliasSeparated aliasE k (by omega) (by omega)

/-- Once the outer parent has taken its next step, even guard support cannot
reappear before age 8, or age 9 after a target turn change. -/
theorem outerSupport {s : ℕ} (e : Parent p w t h (!(w.dir t)))
    (later : Support ((p.pos h (t+2+s)).val - (w.site (t+2+s)).val : ℤ)) :
    7 ≤ s ∧ (w.dir (t+1) ≠ w.dir t → 8 ≤ s) := by
  obtain ⟨z,a,b,c⟩ := outerGap e
  have g := physicalGap p w (t+2) s h a
  constructor
  · by_contra! small
    obtain ⟨y,k,l,u,m,n⟩ := gapBound g (by omega : -4 ≤ z) (by omega : z ≤ 4)
    have d := size_mono (show s ≤ 6 by omega)
    change size s ≤ 64 at d
    have := supportSeparated later k (by omega) (by omega)
    omega
  intro ne
  by_contra! small
  obtain ⟨y,k,l,u,m,n⟩ := gapBound g (c ne).1 (c ne).2
  have d := size_mono (show s ≤ 7 by omega)
  change size s ≤ 128 at d
  have := supportSeparated later k (by omega) (by omega)
  omega

#print axioms outerSupport
#print axioms pair
#print axioms nearRole
#print axioms simultaneous
#print axioms outerAge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
