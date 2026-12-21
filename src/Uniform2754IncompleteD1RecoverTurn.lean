import Uniform2754IncompleteD1TraceJoin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x x' : Ticket}
variable {y y' : Fin n → Ticket} {b b' : Trace n j}
variable {K : Finset (Fin n)} {H : Conditions n} {p : Option (WaitingPair n)}

theorem parentBit (K : Finset (Fin n)) (p : Option (WaitingPair n)) (x : Ticket)
    (y : Fin n → Ticket) (t : ℕ) : (realized K p x y t).parent = Event.turn x t := by
  cases p <;> rfl

theorem recoverThin (h : Event.turn x' t = Event.turn x t)
    (lanes : history (thinLanes H K (K.filter fun i => Event.turn (y i) t = Event.turn x t)
      t (Event.turn x t)) y') :
    (K.filter fun i => Event.turn (y' i) t = Event.turn x' t) =
      K.filter fun i => Event.turn (y i) t = Event.turn x t := by
  ext i
  rw [mem_filter,mem_filter,h]
  by_cases hi : i ∈ K
  · have bit := (lanes i).2 hi
    simp only [thinBits,mem_filter,hi,true_and] at bit
    rw [bit]
    by_cases eq : Event.turn (y i) t = Event.turn x t <;> simp [eq]
  simp [hi]

theorem recoverTurn (ready : readyPair k t H K p) (h : Event.turn x' t = Event.turn x t)
    (lanes : history ((realized K p x y t).lanes p H K t) y') :
    history H y' ∧ realized K p x' y' t = realized K p x y t := by
  cases p with
  | none =>
    refine ⟨fun i => (lanes i).1,?_⟩
    unfold realized
    rw [recoverThin h (H:=H) (K:=K) (y:=y) (y':=y') lanes,h]
  | some w =>
    have thin : history (thinLanes H K (K.filter fun i => Event.turn (y i) t = Event.turn x t)
        t (Event.turn x t)) y' := fun i => (lanes i).1
    have left : Event.turn (y' w.inner) t = Event.turn (y w.inner) t := by
      simpa [realized] using (lanes w.inner).2 (by simp)
    have right : Event.turn (y' w.outer) t = Event.turn (y w.outer) t := by
      simpa [realized,(ready w rfl).1.symm] using (lanes w.outer).2 (by simp)
    refine ⟨fun i => (thin i).1,?_⟩
    have eq := recoverThin h thin
    simp only [realized]
    rw [eq,h,left,right]

#print axioms recoverTurn
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
