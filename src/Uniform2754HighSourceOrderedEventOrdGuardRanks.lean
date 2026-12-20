import Uniform2754HighSourceOrderedEventOrdGuardWords
import Uniform2754HighSourceOrderedEventOrdGuardArrival

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice

def compDigits (s : GuardWord) (τ : LastDraw) :=
  digitsSet (lastOf τ.2.2) s τ.1 τ.2.1

def arriveDigits (s : GuardWord) (τ : Residual) :=
  (digitsSet (lastOf τ.2) s false τ.1).erase 2

def law {α : Type} [Fintype α] (F : α → Finset (Fin 3)) (S : Finset (Fin 3)) : ℚ :=
  ((univ.filter (fun τ => F τ = S)).card : ℚ) / Fintype.card α

theorem law_perm {α : Type} [Fintype α] (f g : α → Finset (Fin 3))
    (p : α → α) (hp : Function.Involutive p) (h : ∀ τ, f τ = g (p τ)) :
    law f = law g := by
  funext S
  unfold law
  have he : (univ.filter (fun τ => f τ = S)).card = (univ.filter (fun τ => g τ = S)).card := by
    apply Finset.card_equiv hp.toPerm
    intro i
    simp only [mem_filter,mem_univ,true_and,h]
    rfl
  rw [he]

variable (k : Fin 3) (x : Ticket)

theorem comp_rank :
    compLaw k x = law (compDigits (Event.last x)) := by
  have he : compLaw k x = law (compAtoms k x) := by
    funext s
    simp [compLaw,law,Fintype.card_prod]
  rw [he]
  let p : LastDraw → LastDraw := fun τ =>
    (τ.1 ^^ Event.turn x 44,τ.2.1 ^^ Event.turn x 45,τ.2.2)
  apply law_perm _ _ p
  · rintro ⟨u,v,r⟩
    simp [p]
  intro τ
  exact digits_exact _ _ rfl

theorem arrive_rank :
    arrivalLaw k x = law (arriveDigits (Event.last x)) := by
  have he : arrivalLaw k x = law (arrivalAtoms k x) := by
    funext s
    simp [arrivalLaw,law,Fintype.card_prod,Residual]
  rw [he]
  let p : Residual → Residual := fun τ => (τ.1 ^^ Event.turn x 45,τ.2)
  apply law_perm _ _ p
  · rintro ⟨v,r⟩
    simp [p]
  intro τ
  rw [arrivalAtoms,digits_exact (compEnd k x (Event.turn x 44) τ.1 τ.2) (Event.terminal k x) rfl]
  change (digitsSet (lastOf τ.2) (Event.last x) (Event.turn x 44 ^^ Event.turn x 44)
    (τ.1 ^^ Event.turn x 45)).erase 2 = _
  simp only [Bool.xor_self]
  rfl

#print axioms comp_rank
#print axioms arrive_rank
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
