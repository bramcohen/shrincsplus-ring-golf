import Uniform2754HighSourceOrderedEventOrdSourceAverage

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

def byTurn (k : Fin 3) (j n : ℕ) (value : Ticket → ℚ) (price : Bits n → ℚ) : Prop :=
  ∀ b, avg (fun r => if targetBits k r j n = b then value r else 0) ≤
    avg (fun r => if targetBits k r j n = b then price b else 0)

theorem byTurn.bound {k : Fin 3} {j n : ℕ} {value : Ticket → ℚ} {price : Bits n → ℚ}
    (h : byTurn k j n value price) (hi : j+1+n ≤ 46) : avg value ≤ avg price := by
  rw [←target_average k hi price]
  let key := fun r => targetBits k r j n
  have hl : avg value = ∑ b, avg (fun r => if key r = b then value r else 0) := by
    rw [← avgSeries (fun r b => if key r = b then value r else 0)]
    simp
  have hr : avg (fun r => price (key r)) =
      ∑ b, avg (fun r => if key r = b then price b else 0) := by
    rw [← avgSeries (fun r b => if key r = b then price b else 0)]
    simp
  exact hl.trans_le ((sum_le_sum fun b _ => h b).trans_eq hr.symm)

#print axioms byTurn.bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
