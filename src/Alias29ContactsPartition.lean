import Alias29ContactsLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 10500
abbrev Occurrence := Fin 3 → (n : ℕ) → Bucket n → Ticket → Prop
def directHit : Occurrence := fun k _ a r => ordinaryEvent k a r
def shallow : Occurrence := fun k _ a r => Event.regular k a r ∧
    (∃ i < 44, ¬Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) i) ∧
    ∀ i < 44, Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) i ∨
      Immediate (Event.tapes k a) (Event.path k r) i
def deepAt (i : ℕ) : Occurrence := fun k _ a r => Event.regular k a r ∧
    First (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) i
def regularHit : Occurrence := fun k n a r => Event.regular k a r
def occurrenceCost (p : Occurrence) (k : Fin 3) (n : ℕ) :=
  avg (fun a : Bucket n => Load.unitCap k * avg (fun r : Ticket => Masks.ind (p k n a r)))

variable (k : Fin 3) {n : ℕ} (a : Bucket n) (r : Ticket)
theorem deepWitness {i : ℕ} (h : deepAt i k n a r) :
    let p := Event.tapes k a
    let w := Event.path k r
    ∃ b, Joined p (44-i) (i+2) (step (Sibling w i) b) ∧
      ¬Visited p (i+2) (step (Sibling w i) b) ∧ ¬Sent p (i+1) (step (Sibling w i) b) :=
  deeperChild _ _ h.2.1 (h.1.1 i h.2.1) h.2.2.1 h.2.2.2.1

theorem deepSum {i : ℕ} (h : deepAt i k n a r) :
    ∑ j : Fin 44, Masks.ind (deepAt j.val k n a r) = 1 := by
  rw [sum_eq_single (⟨i,h.2.1⟩ : Fin 44)]
  · exact if_pos h
  · intro j _ ne
    exact if_neg (fun e => ne (Fin.ext (firstUnique _ _ e.2 h.2)))
  · exact fun e => False.elim (e (mem_univ _))

theorem splitMissing : Masks.ind (missing k a r) =
    Masks.ind (shallow k n a r) + ∑ j : Fin 44, Masks.ind (deepAt j.val k n a r) := by
  by_cases h : missing k a r
  · have f := h.1
    rw [Masks.ind,if_pos h]
    rcases Contacts.partition (Event.tapes k a) (Event.path k r) f.1 with d|s|⟨i,m,_⟩
    · exact (h.2 ⟨d,f.2⟩).elim
    · have z (j : Fin 44) : ¬deepAt j.val k n a r := by
        intro e
        exact (s.2 j.val j.isLt).elim e.2.2.1 e.2.2.2.1
      have l : shallow k n a r := ⟨f,s⟩
      simp [Masks.ind,l,z]
    · have l : ¬shallow k n a r := fun e => (e.2.2 i m.1).elim m.2.1 m.2.2.1
      rw [deepSum k a r (i:=i) ⟨f,m⟩]
      simp [Masks.ind,l]
  have no (j : Fin 44) : ¬deepAt j.val k n a r :=
    fun e => h ⟨e.1,fun d => e.2.2.1 (d.1 _ j.isLt)⟩
  have b : ¬shallow k n a r := by
    rintro ⟨f,⟨i,hi,p⟩,_⟩
    exact h ⟨f,fun d => p (d.1 i hi)⟩
  simp [Masks.ind,h,no,b]
#print axioms splitMissing
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
