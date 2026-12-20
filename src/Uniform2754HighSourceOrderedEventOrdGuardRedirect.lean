import Uniform2754HighSourceOrderedEventOrdGuardLog

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
variable (k : Fin 3) (x z : Ticket)

theorem redirect (u v : Bool) :
    ∃ y, past44 y x ∧ Event.turn y 44 = u ∧ Event.turn y 45 = v := by
  let y := tcoords.symm ((tcoords x).1,turnsEq.symm (u,v,0))
  have he : tcoords y = ((tcoords x).1,turnsEq.symm (u,v,0)) :=
    tcoords.apply_symm_apply _
  have ht := turns_eq y
  rw [he,turnsEq.apply_symm_apply] at ht
  have hp := congrArg Prod.fst he
  change (tcoords y).1 = (tcoords x).1 at hp
  simp only [tcoords,Equiv.coe_fn_mk,Prod.mk.injEq] at hp
  exact ⟨y,⟨hp.1.1,hp.1.2,hp.2⟩,(Prod.mk.inj ht).1,(Prod.mk.inj (Prod.mk.inj ht).2).1⟩

theorem redirect_log {w : Ticket} (h : past44 w x) :
    kept k w z = kept k x z := by
  funext y
  have hr : ∀ t < 44, ∀ i, resolves k w i t ↔ resolves k x i t := by
    intro t ht i
    have hd : (Event.path k w).dir t = (Event.path k x).dir t := low_turn h ht
    simp only [resolves,Sibling,low_site k h ht.le,hd,Event.digits,h.2.2]
  unfold kept sameLog
  apply propext
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    rw [hr t ht,hr t ht]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  simp only [onS,low_site k h ht]

#print axioms redirect_log
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
