import Uniform2754ChainLateProofFirst
import Uniform2754ChainLateProofDirectSite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

abbrev ChoiceAt (n : ℕ) := (Fin n × Bool) ⊕ (Bool → Fin n)
abbrev Schedule (n j : ℕ) := Fin j → ChoiceAt n

def selected (k : Fin 3) (x : Ticket) (b : Bucket n) (t : ℕ) : ChoiceAt n → Prop
  | .inl (i,u) => directObservation (Event.path k x) (Event.path k (b i)) t u ∧
      (u = false → Event.digits x t ≤ Event.digits (b i) t)
  | .inr p => ¬Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t ∧
      ∀ z, Pair ((Event.path k (b (p z))).site (t+1)) (Alias29.step (Sibling (Event.path k x) t) z)

theorem selectOne {b : Bucket n} (h : prior k j x b) (t : Fin j) :
    ∃ a, selected k x b t.val a := by
  by_cases e : Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t.val
  · rcases e with ⟨i,hi⟩ | ⟨i,hi,cost⟩
    · exact ⟨.inl (i,true),hi,by simp⟩
    · exact ⟨.inl (i,false),hi,fun _ => cost⟩
  have imm := (h.2.2.2 t.val t.isLt).resolve_left e
  unfold Immediate at imm
  choose p hp using imm
  exact ⟨.inr p,e,hp⟩

theorem selectSchedule {b : Bucket n} (h : prior k j x b) :
    ∃ a : Schedule n j, ∀ t, selected k x b t.val (a t) := by
  exact Classical.axiomOfChoice (selectOne h)

def selectedInner (a : Schedule n j) (w : Path) (fallback : Fin n) : Fin n :=
  if h : 0 < j then
    match a ⟨j-1,by omega⟩ with
    | .inl _ => fallback
    | .inr p => p (w.dir (j-1))
  else fallback

theorem innerAt (a : Schedule n j) (w : Path) (fallback : Fin n)
    (t : Fin j) (last : t.val+1 = j) (p : Bool → Fin n) (hp : a t = .inr p) :
    selectedInner a w fallback = p (w.dir t.val) := by
  unfold selectedInner
  rw [dif_pos (by omega),show (⟨j-1,by omega⟩ : Fin j) = t by ext; simp; omega,hp]
  simp only [show j-1=t.val by omega]
#print axioms selectSchedule
#print axioms innerAt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
