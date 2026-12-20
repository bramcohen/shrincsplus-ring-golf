import Uniform2754ChainOrderedProofLateBits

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

/-- Each price is a conditional average for the specified target bits.
All remaining bits and ranks are still averaged. -/
def byWindow (k : Fin 3) (a d : ℕ) (value : Ticket → ℚ) (price : Bits d → ℚ) : Prop :=
  ∀ b, avg (fun r => if read (Event.path k r) a d = b then value r else 0) ≤
    avg (fun r => if read (Event.path k r) a d = b then price b else 0)

theorem window_bound {a d : ℕ} {value : Ticket → ℚ} {price : Bits d → ℚ}
    (hi : a+d ≤ 46) (h : byWindow k a d value price) : avg value ≤ avg price := by
  rw [← target_average k hi price]
  let key := fun r => read (Event.path k r) a d
  have hl : avg value = ∑ b, avg (fun r => if key r = b then value r else 0) := by
    rw [← avgSeries (fun r b => if key r = b then value r else 0)]
    simp
  have hr : avg (fun r => price (key r)) =
      ∑ b, avg (fun r => if key r = b then price b else 0) := by
    rw [← avgSeries (fun r b => if key r = b then price b else 0)]
    simp
  exact hl.trans_le ((sum_le_sum fun b _ => h b).trans_eq hr.symm)

#print axioms window_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
