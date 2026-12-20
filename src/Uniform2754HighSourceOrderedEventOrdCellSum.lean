import Uniform2754HighSourceOrderedEventOrdCellFloor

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

theorem filtered_mass (a : g ∈ filtered k n j m) (r : Ticket) :
    probability (markers k r j g) ≤ (1/2048:ℚ)^g.length := by
  let P := fun i : Fin g.length => Reentry.Uniform2754.HighSource.occupied k r j (g.get i)
  change probability (Reentry.Uniform2754.HighSource.history P) ≤ _
  rw [historyProb]
  have h : ∀ i, probability (P i) ≤ 1/2048 := by
    intro i
    exact floor_fee a r (g.get i) (List.get_mem g i)
  simpa using prod_le_prod (s := univ) (f := fun i => probability (P i))
    (g := fun _ => (1/2048:ℚ)) (fun _ _ => probNN _) (fun i _ => h i)

theorem filtered_draw (a : g ∈ filtered k n j m) (r : Ticket) :
    drawPrice k n j g r ≤ charge n g * rest k n j g r := by
  rw [drawFactor,charge]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (filtered_mass a r) (Nat.cast_nonneg _)) (restNN ..)

theorem all_filtered (hi : j ≤ 25) (small : m.val < 8) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m ≤ Load.unitCap k *
      ∑ g ∈ filtered k n j m, charge n g * avg (rest k n j g) := by
  apply (filteredPrice (by omega : j < 44) m (Or.inl small)).trans
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  have he : avg (fun y => ∑ g ∈ filtered k n j m, charge n g * rest k n j g y) =
      ∑ g ∈ filtered k n j m, charge n g * avg (rest k n j g) := by
    unfold avg
    rw [sum_comm,sum_div]
    simp only [← mul_sum,mul_div_assoc]
  rw [← he]
  exact avgMono fun y => sum_le_sum fun g hg => filtered_draw hg y

#print axioms all_filtered
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
