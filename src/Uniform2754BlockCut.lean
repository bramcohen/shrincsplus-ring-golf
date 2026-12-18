import Alias29ContactsPhysicalRun
import Alias29ContactsTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
open Contacts Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

/-- Only original centers, just before the indicated slot. -/
def original (i : Fin 4) : Run → Prop
  | .initial j => i.val ≤ j
  | _ => False

def activation : Run → Prop
  | .visit _ | .send _ | .joins _ _ => True
  | _ => False

def compares (e : Event) := e=.follow ∨ e=.send
def automatic (e : Event) := e=.visit ∨ e=.depart
def pays (e : Event) (y x : ℕ) := automatic e ∨ compares e ∧ x≤y

theorem paysBid (e : Event) (y x : ℕ) : pays e y x ↔ x < e.bid x y := by
  cases e <;> simp [pays,automatic,compares,Event.bid]

theorem paysAtom (r : Run) (h : r.valid) (i : Fin 4) (y x boost : ℕ) :
    pays (r.atSlot i) y x ↔
      (r.atom boost).visit=i.val ∨ Paths.select (r.atom boost) i ∧ x≤y := by
  rw [paysBid,←not_le,r.capTest boost h i x y x]
  by_cases m : (r.atom boost).visit=i.val <;> simp [m]

theorem lower {r : Run} {i : Fin 4} (h : original i r)
    (n : ¬automatic (r.atSlot i)) : compares (r.atSlot i) := by
  cases r <;> simp only [original,automatic,compares,Run.atSlot] at *
  all_goals first | contradiction | split_ifs at * <;> simp_all <;> omega

theorem upper {r : Run} {i : Fin 4} (h : compares (r.atSlot i)) :
    original i r ∨ activation r := by
  cases r <;> simp only [original,activation,compares,Run.atSlot] at *
  all_goals first | exact Or.inr trivial | simp_all; done | split_ifs at * <;> simp_all <;> omega

variable {H : Type} [Fintype H] (r : H → Run)
def old (i : Fin 4) := univ.filter fun h => original i (r h)
def fresh := univ.filter fun h => activation (r h)
def tested (i : Fin 4) := univ.filter fun h => compares ((r h).atSlot i)

theorem oldMono {i j : Fin 4} (h : i ≤ j) : old r j ⊆ old r i := by
  intro a m
  simp only [old,mem_filter,mem_univ,true_and] at m ⊢
  cases e : r a <;> rw [e] at m <;> simp only [original] at *
  all_goals first | contradiction | exact Nat.le_trans h m

theorem bound (i : Fin 4) :
    (tested r i).card ≤ (old r i).card + (fresh r).card := by
  letI : DecidableEq H := Classical.typeDecidableEq H
  refine le_trans (card_le_card (t:=old r i ∪ fresh r) ?_) (card_union_le ..)
  intro h e
  simp only [tested,old,fresh,mem_union,mem_filter,mem_univ,true_and] at e ⊢
  exact upper e

theorem floorCount (i : Fin 4) (none : ∀ h,¬automatic ((r h).atSlot i)) :
    (old r i).card ≤ (tested r i).card := by
  apply card_le_card
  intro h e
  simp only [tested,old,mem_filter,mem_univ,true_and] at e ⊢
  exact lower e (none h)

variable (tag : H → Fin 4 → ℕ) (target : Fin 4 → ℕ)
def exactAt (i : Fin 4) := ∃ h,pays ((r h).atSlot i) (tag h i) (target i)
def cutAt (i : Fin 4) := exactAt r tag target i ∨ 8 ≤ (old r i).card + (fresh r).card

theorem nested (i : Fin 4) :
    ((exactAt r tag target i ∨ 8 ≤ (old r i).card) →
      (exactAt r tag target i ∨ 8 ≤ (tested r i).card)) ∧
    ((exactAt r tag target i ∨ 8 ≤ (tested r i).card) → cutAt r tag target i) := by
  constructor
  · rintro (e|e)
    · exact Or.inl e
    by_cases z : exactAt r tag target i
    · exact Or.inl z
    exact Or.inr (e.trans (floorCount r i (fun h a => z ⟨h,Or.inl a⟩)))
  exact Or.imp_right (fun e => e.trans (bound r i))

def noHitExact (X : Finset (Fin 4)) := ∀ i∈X,¬exactAt r tag target i
def noHitCut (X : Finset (Fin 4)) := ∀ i∈X,¬cutAt r tag target i

theorem earliest (X : Finset (Fin 4)) (h : X.Nonempty) :
    noHitCut r tag target X ↔ noHitExact r tag target X ∧
      (old r (X.min' h)).card + (fresh r).card < 8 := by
  constructor
  · intro e
    exact ⟨fun i u a => e i u (Or.inl a),lt_of_not_ge (fun a =>
      e _ (X.min'_mem h) (Or.inr a))⟩
  rintro ⟨e,b⟩ i u (a|a)
  · exact e i u a
  have k := card_le_card (oldMono r (X.min'_le _ u))
  omega

theorem empty : noHitCut r tag target ∅ := by simp [noHitCut]

theorem weighted (X : Finset (Fin 4)) (F : ℕ → ℚ) (nn : ∀ n,0≤F n) :
    (if ∀ i∈X,exactAt r tag target i then F (survivors r) else 0) ≤
      (if ∀ i∈X,cutAt r tag target i then F (survivors r) else 0) := by
  by_cases e : ∀ i∈X,exactAt r tag target i
  · rw [if_pos e,if_pos (show ∀ i∈X,cutAt r tag target i from fun i u => Or.inl (e i u))]
  rw [if_neg e]
  split
  · exact nn _
  exact le_rfl

#print axioms earliest
#print axioms weighted
end
end Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
