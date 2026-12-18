import Uniform2754OrdinaryHistoryProbeOwnerShare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


open Signed
theorem singleTerm (g : D → ℚ × ℚ) (f : ℕ → ℚ) (x : Owners D E F N W)
    (hx : x ∈ rows univ E F N W r) (U : Finset D) :
    term g univ (earlyShared x) U * f (0+(U \ earlyShared x).card) =
      if earlyShared x ⊆ U then term g univ ∅ U * f (U.card-r) else 0 := by
  have e : (earlyShared x).card=r := (earlyCount x).trans (mem_filter.mp hx).2.2
  rw [termMask g _ _ (subset_univ _)]
  split
  · rename_i h
    rw [zero_add,card_sdiff_of_subset h,e]
  rw [zero_mul]

theorem swapMasks (g : D → ℚ × ℚ) (L : List D) (h : L.Nodup) (all : L.toFinset=univ)
    (r : ℕ) (f : Owners D E F N W → ℕ → ℚ) :
    (∑ x ∈ rows (univ : Finset D) E F N W r, mix (L.map (booked g (earlyShared x))) (f x) 0) =
      ∑ U ∈ (univ : Finset D).powerset, term g univ ∅ U *
        ∑ x ∈ rows U E F N W r,f x (U.card-r) := by
  simp_rw [expandMix g _ L h,all,contrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  conv_rhs => rw [←fullRows (U:=U),mul_sum,sum_filter]
  exact sum_congr rfl (fun x hx => singleTerm g (f x) x hx U)

#print axioms swapMasks
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
