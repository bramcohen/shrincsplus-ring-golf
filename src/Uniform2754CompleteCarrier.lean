import Uniform2754CompleteOrdered
import Uniform2754ChainOrderedProofNear
import Uniform2754ChainOrderedProofLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover


/-- Keep the auxiliary ticket separate from the real labels. On each
branch the same relative run is forced on the target on the left and
on the auxiliary ticket on the right. Both averages then use exactly
the same stopping weights, including the branch with no departure. -/
theorem carrierBridge {k : Fin 3} {n : ℕ} {j : Fin 44} {m : Fin 8}
    {g : List Tile} (hi : j.val ≤ 27) (hm : m.val < 7)
    (hg : g ∈ filtered k n j.val m.succ)
    (fee : Bucket n → Ticket → ℚ)
    (branch : ∀ d ≤ generation g,
      let pin := force j.val d (len (generation g) d)
      avg (fun r => drawPrice k n j.val g (pin r)) ≤
        avg (fun v => avg (fun X => fee X (pin v)))) :
    avg (drawPrice k n j.val g) ≤ avg (fun v => avg (fun X => fee X v)) := by
  have size : m.succ.val < 8 := by rw [Fin.val_succ]; omega
  have gen := (nearSlot hg size).2.1
  have endAt : j.val + 1 + generation g ≤ 46 := by omega
  rw [← stopped_eq _ _ _ endAt, ← stopped_eq j.val (generation g)
    (fun v => avg (fun X => fee X v)) endAt]
  exact sum_le_sum fun d hd => div_le_div_of_nonneg_right
    (branch d (Nat.le_of_lt_succ (mem_range.mp hd))) (by positivity)

/-- A different carrier price may be selected per route, before taking
the target average. -/
theorem carrierGroup {k : Fin 3} {n : ℕ} {j : Fin 44} {m : Fin 8}
    (hj : Ordinary2754.interior j.val) (hi : j.val ≤ 27) (hm : m.val < 7)
    (fee : List Tile → Bucket n → Ticket → ℚ)
    (branch : ∀ g ∈ filtered k n j.val m.succ, ∀ d ≤ generation g,
      let pin := force j.val d (len (generation g) d)
      avg (fun r => drawPrice k n j.val g (pin r)) ≤
        avg (fun v => avg (fun X => fee g X (pin v)))) :
    occurrenceCost (Ordinary2754.Triple.Repair.Lag.Physical.Sizes.group j.val m) k n ≤
      Load.unitCap k * ∑ g ∈ filtered k n j.val m.succ,
        avg (fun v => avg (fun X => fee g X v)) := by
  refine (orderedGroup hj m hm).trans (mul_le_mul_of_nonneg_left ?_ (Load.capPos k))
  conv_lhs => unfold avg; rw [sum_comm, sum_div]
  exact sum_le_sum fun g hg => carrierBridge hi hm hg (fee g) (branch g hg)

#print axioms carrierGroup
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
