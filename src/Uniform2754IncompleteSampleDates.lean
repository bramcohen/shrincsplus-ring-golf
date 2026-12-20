import Uniform2754IncompleteStops

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

variable {k : Fin 3} {n i : ℕ} {x : Ticket} {b : Bucket n}

namespace Plan
variable (P : Plan k i x b) {y : Bucket n}

theorem kept {a : Fin n} (hy : history P.box y) (pos : 0 < P.stop a) :
    (∀ t ≤ P.stop a, (Event.path k (y a)).site t = (Event.path k (b a)).site t) ∧
    ∀ s ≤ i, Event.digits (y a) s = Event.digits (b a) s := by
  have h := hy a
  rwa [box,if_neg pos.ne'] at h

theorem centersAgree (hy : history P.box y) (a : Fin n) {t : ℕ} (le : t ≤ P.stop a) :
    centered k x y a t ↔ centered k x b a t := by
  by_cases h : P.stop a = 0
  · have zero : t = 0 := by omega
    subst t
    have off := hy a
    have old := P.contains a
    rw [box,if_pos h] at off old
    have miss (z : Bucket n) (ne : Event.owner k (z a) ≠ Event.owner k x) :
        ¬centered k x z a 0 := by
      intro eq
      exact ne (Fin.ext (congrArg (fun s : Site => s.val) eq))
    exact iff_of_false (miss _ off) (miss _ old)
  unfold centered
  rw [(P.kept hy (Nat.pos_of_ne_zero h)).1 t le]

theorem replayDates (hy : history P.box y) (a : Fin n) (t : ℕ) (le : t ≤ i+1) :
    observed (centered k x y a) (logged P.action a) t ↔
      observed (centered k x b a) (logged P.action a) t := by
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
    rw [observed,observed,ih (by omega)]
    by_cases h : observed (centered k x b a) (logged P.action a) t
    · rw [P.centersAgree hy a (P.keeps ⟨by omega,h⟩)]
    simp [h]

theorem finalDate (hy : history P.box y) (a : Fin n) :
    P.stop a ≤ i+1 ∧ observed (centered k x y a) (logged P.action a) (P.stop a) ∧
      ∀ t ≤ i+1, observed (centered k x y a) (logged P.action a) t → t ≤ P.stop a := by
  refine ⟨P.bound a,(P.replayDates hy a _ (P.bound a)).mpr ?_,
    fun t ht h => P.keeps ⟨ht,(P.replayDates hy a _ ht).mp h⟩⟩
  rcases P.last a with z|h
  · rw [z]
    trivial
  exact h.2.2

#print axioms finalDate
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
