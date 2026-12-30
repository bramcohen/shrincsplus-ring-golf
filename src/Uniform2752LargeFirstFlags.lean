import Uniform2752LargeFirstBands

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

def lagBit (active : ℕ → Bool) (b d : ℕ) :=
  if d ≤ b then (active (b-d)).toNat else 0

theorem lag_le (active : ℕ → Bool) (b d : ℕ) : lagBit active b d ≤ 1 := by
  unfold lagBit
  split
  · cases active (b-d) <;> decide
  · decide

def recent (active : ℕ → Bool) (b : ℕ) : Fin 8 :=
  ⟨4*lagBit active b 3 + 2*lagBit active b 2 + lagBit active b 1,
    by have := lag_le active b 3; have := lag_le active b 2; have := lag_le active b 1; omega⟩

theorem recent_step (active : ℕ → Bool) (b : ℕ) :
    (recent active (b+1)).val = (2*(recent active b).val + (active b).toNat) % 8 := by
  have shift (d : ℕ) : lagBit active (b+1) (d+1) = lagBit active b d := by
    simp [lagBit]
  have here : lagBit active (b+1) 1 = (active b).toNat := by simp [lagBit]
  have small := (recent active (b+1)).isLt
  simp only [recent,here,shift 1,shift 2] at small ⊢
  omega

theorem recent_arrivals (active : ℕ → Bool) (b : ℕ) :
    (recent active b).val / 2 = 2*lagBit active b 3 + lagBit active b 2 := by
  have := lag_le active b 1
  simp only [recent]
  omega

theorem recent_guard (active : ℕ → Bool) :
    4 ≤ (recent active 11).val ↔ active 8 = true := by
  have := lag_le active 11 1
  have := lag_le active 11 2
  have h : lagBit active 11 3 = (active 8).toNat := rfl
  simp only [recent,h]
  cases active 8 <;> simp <;> omega

variable {L : Type}

def paidAt (p : Tapes L) (w : Path) (u : L → ℕ → ℕ) (v : ℕ → ℕ) (t : ℕ) :=
  ∃ l, p.pos l t = w.site t ∧ (p.dir l t ≠ w.dir t ∨ v t ≤ u l t)

theorem paid_direct {p : Tapes L} {w : Path} {u : L → ℕ → ℕ} {v : ℕ → ℕ} {t : ℕ}
    (h : paidAt p w u v t) : Direct p w u v t := by
  obtain ⟨l,center,h⟩ := h
  by_cases same : p.dir l t = w.dir t
  · right
    exact ⟨l,by rw [center,same] <;> rfl,h.resolve_left (not_not.mpr same)⟩
  · left
    have away : p.dir l t = !(w.dir t) := by
      cases h1 : p.dir l t <;> cases h2 : w.dir t <;> simp_all
    exact ⟨l,by rw [p.follows,center,away] <;> rfl⟩

theorem unpaid_parent {p : Tapes L} {w : Path} {u : L → ℕ → ℕ} {v : ℕ → ℕ} {t : ℕ}
    (no : ¬ paidAt p w u v t) (h : Direct p w u v t) :
    ∃ l, p.pos l t ≠ w.site t ∧ ∃ b, step (p.pos l t) b = Sibling w t := by
  rcases h with ⟨l,e⟩ | ⟨l,e,rank⟩
  · rw [p.follows] at e
    refine ⟨l,?_,p.dir l t,e⟩
    intro c
    apply no
    refine ⟨l,c,Or.inl ?_⟩
    intro same
    rw [c,same,Sibling] at e
    have z := congrArg Fin.val e
    cases e1 : w.dir t <;> simp [step,e1] at z <;> omega
  · exact ⟨l,fun c => no ⟨l,c,Or.inr rank⟩,_,e⟩

variable {q : ℕ}

def unpaid (k : Fin 3) (a : Bucket q) (r : Ticket) (t : ℕ) :=
  ¬ paidAt (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t

def activity (k : Fin 3) (a : Bucket q) (r : Ticket) (j b : ℕ) : Bool :=
  decide (∃ i : Fin 4, j < 4*b+i.val ∧ 4*b+i.val ≤ 35 ∧ unpaid k a r (4*b+i.val))

theorem first_unpaid {k : Fin 3} {a : Bucket q} {r : Ticket} {j : ℕ}
    (hit : prefixOK k j a r) : unpaid k a r j :=
  fun h => hit.2.1 (paid_direct h)

theorem prior_contact {k : Fin 3} {a : Bucket q} {r : Ticket} {j t : ℕ}
    (hit : prefixOK k j a r) (early : t < j) (no : unpaid k a r t) :
    (∃ l, (Event.tapes k a).pos l t ≠ (Event.path k r).site t ∧
      ∃ b, step ((Event.tapes k a).pos l t) b = Sibling (Event.path k r) t) ∨
      Immediate (Event.tapes k a) (Event.path k r) t :=
  (hit.2.2 t early).imp_left (unpaid_parent no)

theorem after_nine (k : Fin 3) (a : Bucket q) (r : Ticket) (j b : ℕ) (hb : 9 ≤ b) :
    activity k a r j b = false := by
  unfold activity
  apply decide_eq_false
  rintro ⟨i,_,h,_⟩
  omega

#print axioms prior_contact
#print axioms recent_guard
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
