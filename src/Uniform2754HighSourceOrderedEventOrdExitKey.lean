import Uniform2754HighSourceOrderedEventOrdLinkRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable (k : Fin 3) (d : ℕ) {n : ℕ}

/-- The history at a boundary, including the boundary after the last block. -/
def exitKey (z : Population n) :=
  (Event.path k z.1, fun j : Fin (4*d) => Event.digits z.1 j.val,
    fun i => logKey k z.1 (4*d) (z.2 i))

def exitCell (z w : Population n) :=
  Event.path k w.1 = Event.path k z.1 ∧
  (∀ t < 4*d, Event.digits w.1 t = Event.digits z.1 t) ∧
  ∀ i, sameLog k z.1 (fun _ => True) (z.2 i) (4*d) (w.2 i)

theorem exitKey_eq (z w : Population n) :
    exitKey k d w = exitKey k d z ↔ exitCell k d z w := by
  unfold exitKey exitCell
  rw [Prod.mk.injEq,Prod.mk.injEq]
  apply and_congr_right
  intro hp
  have ht : (fun j : Fin (4*d) => Event.digits w.1 j.val) =
      (fun j : Fin (4*d) => Event.digits z.1 j.val) ↔
      ∀ t < 4*d, Event.digits w.1 t = Event.digits z.1 t :=
    ⟨fun h t ht => congrFun h ⟨t,ht⟩,fun h => funext fun i => h i.val i.isLt⟩
  rw [ht]
  apply and_congr_right
  intro hd
  rw [funext_iff]
  apply forall_congr'
  intro i
  have he : logKey k w.1 (4*d) (w.2 i) = logKey k z.1 (4*d) (w.2 i) := by
    unfold logKey
    apply Prod.ext
    · funext j
      have hr : resolves k w.1 (w.2 i) j.val ↔ resolves k z.1 (w.2 i) j.val := by
        simp only [resolves,hp,hd _ j.isLt]
      simp only [hr]
    funext j
    have ho : onS k w.1 (w.2 i) j.val ↔ onS k z.1 (w.2 i) j.val := by
      simp only [onS,hp]
    simp only [ho]
  rw [he]
  simpa only [true_and] using key_iff k z.1 (fun _ => True) (4*d) (w.2 i) (z.2 i)

#print axioms exitKey_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
