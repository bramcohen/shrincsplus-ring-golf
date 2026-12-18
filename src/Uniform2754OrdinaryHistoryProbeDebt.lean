import Uniform2754OrdinaryHistoryProbeCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Debt
abbrev Pending := Site → Prop
variable {H : Type} (p : Tapes H)
def openSites (t : ℕ) (a : Pending) : Pending :=
  fun y => (∃ x,a x ∧ ∃ b,step x b=y) ∧ ¬∃ h,Pair (p.pos h t) y

def paid (t : ℕ) (a : Pending) :=
  ∀ x,a x → Contacts.Joined p (46-t) t x

theorem payNext {t : ℕ} (ht : t<46) (a : Pending) :
    paid p t a ↔ paid p (t+1) (openSites p t a) := by
  rw [paid,show 46-t=46-(t+1)+1 by omega]
  constructor
  · intro h y hy
    obtain ⟨⟨x,hx,b,rfl⟩,miss⟩ := hy
    have q := h x hx
    rw [Contacts.Joined] at q
    exact (q b).resolve_right (fun z => miss (suppliedChild p (Or.inr z)))
  intro h x hx
  rw [Contacts.Joined]
  intro b
  by_cases e : ∃ i,Pair (p.pos i t) (step x b)
  · obtain ⟨i,hi⟩ := e
    exact joinedPair p _ hi
  exact Or.inl (h _ ⟨⟨x,hx,b,rfl⟩,e⟩)

variable (w : Path) (j t : ℕ) (good : Prop)
def canAdvance :=
  if t<j then good ∨ Immediate p w t else
  if t=j then ¬(good ∨ Immediate p w t) else True
def issue (a : Pending) : Pending :=
  fun y => openSites p t a y ∨ j ≤ t ∧ ¬good ∧ y=Sibling w t
def backed :=
  (if t=j then ¬(good ∨ Immediate p w t) else
    good ∨ if t ≤ j then Immediate p w t else Contacts.Joined p (45-t) (t+1) (Sibling w t)) ∧
  (t=j → Contacts.Joined p (45-t) (t+1) (Sibling w t))

theorem paidStep (ht : t<46) (a : Pending) :
    paid p t a ∧ backed p w j t good ↔
    canAdvance p w j t good ∧ paid p (t+1) (issue p w j t good a) := by
  have h : paid p (t+1) (issue p w j t good a) ↔
      paid p (t+1) (openSites p t a) ∧
      (j ≤ t → ¬good → Contacts.Joined p (45-t) (t+1) (Sibling w t)) := by
    rw [show 45-t=46-(t+1) by omega]
    constructor
    · exact fun f => ⟨fun x z => f x (.inl z),fun l z => f _ (.inr ⟨l,z,rfl⟩)⟩
    rintro ⟨u,v⟩ y (e|⟨e,m,rfl⟩)
    · exact u y e
    exact v e m
  rw [h,payNext p ht,backed,canAdvance]
  rcases lt_trichotomy t j with e|e|e
  · simp only [e,e.ne,e.le,not_le.mpr e,if_true,if_false];tauto
  · subst t;simp;tauto
  simp only [e.ne',not_le.mpr e,e.le,not_lt.mpr e.le,if_true,if_false];tauto

#print axioms paidStep
end Debt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
