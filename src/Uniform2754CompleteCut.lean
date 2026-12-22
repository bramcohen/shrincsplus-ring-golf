import Uniform2754CompleteOrdered
import Uniform2754ChainOrderedProofLateCharge
import Uniform2754CompletePost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch PhysicalRanks
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option Elab.async false

namespace Forest.Physical.Post
variable {n j t b : ℕ} {g : List Tile} {k : Fin 3} {y : Ticket}

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

/-- Pull the post-release bound outside a fixed size class. A cut at
j + size - 1 already includes every release in that class. -/
def routeFee (k : Fin 3) (n j b : ℕ) (g : List Tile) (y : Ticket) : ℚ :=
  if h : g.length ≤ n ∧ window j g then postFee h.1 h.2 k y b else 0

theorem routeBound {m : Fin 8} (small : m.val < 7)
    (mem : g ∈ filtered k n j m.succ) (lo : j + m.val + 3 ≤ b) (hi : b ≤ 44) :
    drawPrice k n j g y ≤ routeFee k n j b g y := by
  obtain ⟨choice,legal,_⟩ := mem_filter.mp mem
  have size : g.length = m.val+4 := by
    rw [choices, if_pos (show m.succ.val < 8 by rw [Fin.val_succ]; omega)] at choice
    exact Late.Ordered.late_length (List.mem_toFinset.mp choice)
  have ready : ∀ i : Fin g.length, arrival j (g.get i) ≤ b := by
    intro i
    have ht := (legal _ (List.get_mem g i)).1
    unfold arrival
    omega
  unfold routeFee
  by_cases h : g.length ≤ n
  · have a : window j g := fun i => (ready i).trans hi
    rw [dif_pos (And.intro h a)]
    exact postBound h a (by omega) hi ready
  rw [dif_neg (fun a => h a.1), drawPrice, dif_neg h]

theorem groupBound (hj : Ordinary2754.interior j) {m : Fin 8} (small : m.val < 7)
    (lo : j + m.val + 3 ≤ b) (hi : b ≤ 44) :
    occurrenceCost (Sizes.group j m) k n ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ filtered k n j m.succ, routeFee k n j b g y) := by
  refine (orderedGroup hj m small).trans (mul_le_mul_of_nonneg_left ?_ (Load.capPos k))
  exact avgMono fun _ => sum_le_sum fun _ mem => routeBound small mem lo hi

#print axioms groupBound
end Forest.Physical.Post
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
