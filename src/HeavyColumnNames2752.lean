import HeavyColumnBound2752
import HeavyGuardCompare2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

abbrev ListKey (L : Type) (c n : ℕ) := (Fin c ⊕ Fin n) ↪ L

variable {L : Type} {c n : ℕ}

def names (e : ListKey L c n) : Names c n ↪ Unit ⊕ L where
  toFun := Sum.map id e
  inj' := by
    rintro (a|a) (b|b) h <;> simp [e.injective.eq_iff] at h ⊢ <;> assumption

def extra (e : ListKey L c n) (i : Fin n) := e (.inr i)

def leftNames (e : ListKey L c n) := univ.image (fun i : Fin c => e (.inl i))

def includesAll (S : Finset (ListKey L c n)) :=
  ∀ C : Finset L, C.card = c → ∀ g : Fin n → L, Function.Injective g →
    (∀ i, g i ∉ C) → ∃ e ∈ S, leftNames e = C ∧ extra e = g

def order (C : Finset L) (h : C.card = c) : Fin c ≃ ↥C :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe C).trans h)).symm

def canonical [Fintype L] (c n : ℕ) : Finset (ListKey L c n) :=
  univ.filter fun e => ∃ C : Finset L, ∃ h : C.card = c,
    ∀ i : Fin c, e (.inl i) = (order C h i).val

theorem canonical_ok [Fintype L] : includesAll (canonical (L:=L) c n) := by
  intro C hc g inj out
  let f := order C hc
  let a : Fin c ⊕ Fin n → L := Sum.elim (fun i => (f i).val) g
  have ha : Function.Injective a := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (f.injective (Subtype.ext eq))
    · exact False.elim (out j (show g j ∈ C by rw [← show (f i).val = g j from eq]; exact (f i).property))
    · exact False.elim (out i (show g i ∈ C by rw [show g i = (f j).val from eq]; exact (f j).property))
    exact congrArg Sum.inr (inj eq)
  let e : ListKey L c n := ⟨a,ha⟩
  refine ⟨e,mem_filter.mpr ⟨mem_univ _,C,hc,fun _ => rfl⟩,?_,rfl⟩
  ext l
  rw [leftNames,mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (f i).property
  intro h
  obtain ⟨i,hi⟩ := f.surjective ⟨l,h⟩
  exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩

#print axioms canonical_ok
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
