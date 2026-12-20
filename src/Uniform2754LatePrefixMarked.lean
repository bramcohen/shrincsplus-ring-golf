import Uniform2754LatePrefixTurns
import Uniform2754LatePrefixSplit
import Uniform2754LatePrefixRound

/-! The thinning sum used in the executable recurrence, obtained from
fresh ticket bits. The list of marked identities may be ordered by mask
without any assumption that their masks are distinct. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix
variable {t : ℕ}

theorem marked_length {I : Type} [DecidableEq I] (mask : I → ℕ)
    (T : Finset I) (l : List I) (hl : l.Nodup) :
    (partitionMarks mask T l).active.length = (l.toFinset ∩ T).card := by
  induction l with
  | nil => simp [partitionMarks]
  | cons i l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hl
    rw [partitionMarks,List.toFinset_cons]
    by_cases h : i ∈ T
    · have he : insert i l.toFinset ∩ T = insert i (l.toFinset ∩ T) := by
        ext x
        by_cases e : x = i <;> simp [e,h]
      rw [if_pos h,he,card_insert_of_notMem (by simp [no])]
      exact congrArg Nat.succ (ih nd)
    · have he : insert i l.toFinset ∩ T = l.toFinset ∩ T := by
        ext x
        by_cases e : x = i <;> simp [e,h]
      rw [if_neg h,he]
      exact ih nd

theorem marked_thinning (H : Fin n → Ticket → Prop) (K : Finset (Fin n))
    (hi : t < 46) (ready : ∀ i ∈ K, Exposed k t (H i))
    (c : Bool) (l : List (Fin n)) (hl : l.Nodup) (sub : l.toFinset ⊆ K)
    (mask : Fin n → ℕ) (f : Marks → ℕ → ℚ) :
    ∑ S ∈ K.powerset, probability (history (prescribe H K t (thinBits c S))) *
        f (partitionMarks mask (S ∩ l.toFinset) l) (S \ l.toFinset).card =
      probability (history H) * (1/2)^K.card *
        ((splitMarks (l.map mask)).map fun m =>
          ((List.range (K.card-l.length+1)).map fun a =>
            (choose (K.card-l.length) a : ℚ) * f m a).sum).sum := by
  rw [thin_exact H K hi ready c l.toFinset sub (fun T => f (partitionMarks mask T l)),
    split_sum mask l hl,List.toFinset_card_of_nodup hl]
  apply congrArg (probability (history H) * (1/2)^K.card * ·)
  apply sum_congr rfl
  intro T _
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [choose_eq]

#print axioms marked_thinning
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
