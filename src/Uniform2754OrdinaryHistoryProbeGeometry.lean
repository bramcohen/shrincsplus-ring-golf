import Uniform2754OrdinaryHistoryProbePanels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable {n : ℕ} (k : Fin 3) (j : ℕ) (a : Roster n)
def inherited (t : ℕ) :=
  Visited (Event.tapes k a.1) (t+1) (Sibling (Event.path k a.2) t) ∨
    if t ≤ j then Immediate (Event.tapes k a.1) (Event.path k a.2) t else
      Contacts.Joined (Event.tapes k a.1) (45-t) (t+1) (Sibling (Event.path k a.2) t)

def sentAt (t : ℕ) :=
  GoodSend (Event.tapes k a.1) (Event.path k a.2) (Event.digits ∘ a.1) (Event.digits a.2) t

def requirement (t : ℕ) :=
  if t=j then ¬(inherited k j a t ∨ sentAt k a t) else inherited k j a t ∨ sentAt k a t

def fixedTest :=
  Guard (Event.terminal k ∘ a.1) (Event.terminal k a.2) ∧
  Contacts.Joined (Event.tapes k a.1) (45-j) (j+1) (Sibling (Event.path k a.2) j)

theorem preReq {t : ℕ} (h : t ≤ j) :
    (inherited k j a t ∨ sentAt k a t) ↔
    Direct (Event.tapes k a.1) (Event.path k a.2) (Event.digits ∘ a.1) (Event.digits a.2) t ∨
      Immediate (Event.tapes k a.1) (Event.path k a.2) t := by
  rw [inherited,if_pos h,sentAt,Direct]
  tauto

theorem postReq {t : ℕ} (h : j < t) :
    requirement k j a t ↔ Event.valid k a.1 a.2 t := by
  rw [requirement,if_neg h.ne',inherited,if_neg (not_le.mpr h)]
  constructor
  · rintro ((e|e)|e)
    · exact Or.inl (visitedJoined _ _ _ _ e)
    · exact Or.inl e
    exact Or.inr e
  exact fun e => e.imp_left Or.inr

theorem neededRanks (hj : j<44) :
    deepAt j k n a.1 a.2 ↔ fixedTest k j a ∧ ∀ t<44,requirement k j a t := by
  constructor
  · rintro ⟨⟨v,g⟩,_,nd,ni,old⟩
    refine ⟨⟨g,(v j hj).resolve_right (fun h => nd (Or.inr h))⟩,?_⟩
    intro t ht
    rcases lt_trichotomy t j with h|rfl|h
    · rw [requirement,if_neg h.ne,preReq k j a h.le]
      exact old _ h
    · rw [requirement,if_pos rfl,preReq k _ a le_rfl]
      exact fun h => h.elim nd ni
    exact (postReq k j a h).mpr (v _ ht)
  rintro ⟨⟨guard,support⟩,e⟩
  have z := e j hj
  rw [requirement,if_pos rfl,preReq k _ a le_rfl] at z
  have old (t : ℕ) (h : t < j) := e t (lt_trans h hj)
  simp_rw [requirement] at old
  refine ⟨⟨?_,guard⟩,hj,fun x => z (Or.inl x),fun x => z (Or.inr x),?_⟩
  · intro t ht
    rcases lt_trichotomy t j with h|rfl|h
    · exact prefixPass _ _ _ _ ht ((preReq k j a h.le).mp (by simpa only [if_neg h.ne] using old t h))
    · exact Or.inl support
    exact (postReq k j a h).mp (e _ ht)
  intro t h
  exact (preReq k j a h.le).mp (by simpa only [if_neg h.ne] using old t h)

#print axioms neededRanks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
