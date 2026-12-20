import Uniform2754IncompletePrefixSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits OrbitLimits.Suffix
namespace Stem
variable {u : Stem q} {s : Finset Spot} {z : Bucket q × Ticket}

def here (u : Stem q) (k : Fin 3) (z : Bucket q × Ticket) :=
  Event.regular k z.1 z.2 ∧ u.Q z.2 ∧ Uniform2754.HighSource.history u.H z.1

theorem present (ok : u.here k z) (s : Finset Spot) (w : ℚ≥0) :
    (w : ℚ) * Masks.ind (licensed u.f (Event.tapes k z.1) (t+11) u.g s) ≤
      ∑ a : ↥s ↪ Fin q, (w : ℚ) * Masks.ind ((u.box a w).hits k t z) := by
  have nn (a : ↥s ↪ Fin q) : 0 ≤ (w : ℚ) * Masks.ind ((u.box a w).hits k t z) :=
    mul_nonneg (by positivity) (by unfold Masks.ind; split <;> norm_num)
  by_cases e : licensed u.f (Event.tapes k z.1) (t+11) u.g s
  · obtain ⟨a,ha⟩ := serve ok.2.2 e
    have hit : (u.box a w).hits k t z := ⟨ok.1,ok.2.1,ha⟩
    apply le_trans _ (single_le_sum (s:=univ) (fun i _ => nn i) (mem_univ a))
    simp [Masks.ind,e,hit]
  rw [Masks.ind,if_neg e,mul_zero]
  exact sum_nonneg fun i _ => nn i

#print axioms present
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
