import Uniform2754ChainOrderedProofSideCount

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

/-- Average over precisely the targets with the requested direction bits. -/
def fibrePrice (P : Ticket → Prop) (v : Ticket → ℚ) : ℚ :=
  (∑ r ∈ univ.filter P, v r) / ticketCount P

theorem fibre_nn (P : Ticket → Prop) {v : Ticket → ℚ} (h : ∀ r, 0 ≤ v r) :
    0 ≤ fibrePrice P v :=
  div_nonneg (sum_nonneg fun _ _ => h _) (Nat.cast_nonneg _)

theorem fibre_exact (P : Ticket → Prop) (v : Ticket → ℚ) :
    avg (fun r => if P r then v r else 0) =
      avg (fun r => if P r then fibrePrice P v else 0) := by
  unfold avg fibrePrice ticketCount
  rw [← sum_filter,← sum_filter,sum_const,nsmul_eq_mul]
  by_cases e : univ.filter P = ∅
  · simp [e]
  · have pos : (0:ℚ) < (univ.filter P).card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    rw [mul_div_cancel₀ _ pos.ne']

#print axioms fibre_exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
