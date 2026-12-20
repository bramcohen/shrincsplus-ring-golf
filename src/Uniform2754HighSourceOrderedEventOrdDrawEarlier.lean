import Uniform2754HighSourceOrderedEventOrdDrawWord

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

open Paths

variable (k : Fin 3) (x : Ticket) (b : Fin 11) (y : Ticket) (u : WordIndex b)

theorem earlier_digit (t : ℕ) (ht : t < 4*b.val) :
    Event.digits (writeWord b y u) t = Event.digits y t := by
  let i : Fin 11 := ⟨t/4,by omega⟩
  have h : i ≠ b := by
    have : i.val < b.val := by dsimp [i]; omega
    exact ne_of_lt this
  unfold Event.digits
  rw [ordinaryAt _ t i rfl,ordinaryAt _ t i rfl]
  simp only [writeWord,Equiv.apply_symm_apply,Function.update_of_ne h]

theorem word_path_eq (r s : Ticket) (h : r.1 = s.1) :
    Event.path k r = Event.path k s := by
  rcases r with ⟨i,v⟩
  rcases s with ⟨j,w⟩
  change i = j at h
  subst j
  rfl

theorem earlier_resolution (t : ℕ) (ht : t < 4*b.val) :
    resolves k x (writeWord b y u) t ↔ resolves k x y t := by
  have he : Event.path k (writeWord b y u) = Event.path k y :=
    word_path_eq k (writeWord b y u) y (by simp only [writeWord])
  simp only [resolves,he,earlier_digit b y u t ht]

theorem earlier_site (t : ℕ) :
    onS k x (writeWord b y u) t ↔ onS k x y t := by
  unfold onS
  rw [word_path_eq k (writeWord b y u) y (by simp only [writeWord])]

#print axioms earlier_resolution
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
