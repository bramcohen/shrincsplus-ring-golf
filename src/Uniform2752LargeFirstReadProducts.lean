import Uniform2752LargeFirstFillCount
import Uniform2752LargeFirstForcedCount

/-! Product counts for the three independent components of a block fill. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset Retained SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {n c m : ℕ} {S : Miss}

theorem entry_reads (b : Retained.Bits) (x : Fin c → Draw n)
    (w : Fin c → Retained.Bits) :
    (∑ u : Fin c → Retained.Bits, if ∀ i, (completeDraw b 0 (u i) (x i)).2 = w i
      then 1 else 0 : ℕ) = ∏ i, readCount b 0 (x i) (w i) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  refine Eq.trans ?_ ((pi_count (fun (i : Fin c) (v : Retained.Bits) =>
    (completeDraw b 0 v (x i)).2 = w i)).trans ?_)
  · exact same_card _ _ _ _ fun _ => Iff.rfl
  apply prod_congr rfl
  intro i _
  have h := complete_count b 0 (x i) (w i)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at h
  exact (same_card _ _ _ _ fun _ => Iff.rfl).trans h

theorem extra_reads (b : Retained.Bits) (x : Fin m → ↥S × Draw n)
    (w : Fin m → Retained.Bits) :
    (∑ u : Fin m → Retained.Bits, ∏ i, dirMatches (x i).1.val.succ
      (completeDraw b (x i).1.val.succ (u i) (x i).2) (w i)) =
      16^m * ∏ i, readCount b (x i).1.val.succ (x i).2 (w i) := by
  rw [← Fintype.prod_sum (fun (i : Fin m) (v : Retained.Bits) =>
    dirMatches (x i).1.val.succ (completeDraw b (x i).1.val.succ v (x i).2) (w i))]
  simp_rw [padded_count]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

def forcedReads (b : Retained.Bits) (f : Option (Fin 4))
    (x : Fin (must f) → Draw n) (w : Retained.Bits) : ℕ :=
  if f.isSome then ∏ i, readCount b (f.getD 0).succ (x i) w else 16

theorem forced_reads (b : Retained.Bits) (f : Option (Fin 4))
    (x : Fin (must f) → Draw n) (w : Retained.Bits) :
    (∑ u, if f.isSome then forcedMatches f (completeForced b f u x) w else 16) =
    16 * forcedReads b f x w := by
  cases f with
  | none =>
    simp only [forcedReads,Option.isSome_none,Bool.false_eq_true,if_false,sum_const,
      card_univ,nsmul_eq_mul,Nat.cast_id]
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rfl
  | some l =>
    let j : Fin (must (some l)) := ⟨0,Nat.zero_lt_one⟩
    have h (i : Fin (must (some l))) : i = j := by
      have hi : i.val < 1 := i.isLt
      exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))
    have uniq : (univ : Finset (Fin (must (some l)))) = {j} := by
      ext i
      simp [h i]
    simp only [forcedReads,Option.isSome_some,if_true,forcedMatches,completeForced,
      uniq,prod_singleton,Option.getD_some]
    exact padded_count b l.succ (x j) w

#print axioms entry_reads
#print axioms extra_reads
#print axioms forced_reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
