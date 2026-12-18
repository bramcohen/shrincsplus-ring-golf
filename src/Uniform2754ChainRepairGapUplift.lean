import Uniform2754ChainRepairGapRareRate
import Uniform2754ChainRepairGapMerge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Plan
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
variable (d : Plan n k r j i y xs)
def depthPenalty (h : ℕ) (z : Spot) := z.1 - h

theorem distinctPenalty (h : ℕ) (ys : Demand n) :
    (∑ z∈ys.toFinset,(z.i-h)) ≤ ((ys.map SheetMass.bare).map (depthPenalty h)).sum := by
  induction ys with
  | nil => simp
  | cons z ys ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases e : z∈ys.toFinset
    · rw [insert_eq_of_mem e]
      exact ih.trans (Nat.le_add_left ..)
    rw [sum_insert e]
    exact Nat.add_le_add_left ih _

theorem upliftAll :
    (∏ a,d.uplift a) ≤ (2:ℚ)^((xs.map SheetMass.bare).map (depthPenalty d.w.depth)).sum := by
  unfold uplift
  rw [prod_pow_eq_pow_sum]
  apply pow_le_pow_right₀ (by norm_num)
  refine le_trans ?_ (distinctPenalty _ xs)
  let C := (names xs).toFinset
  have inj : Set.InjOn (latest xs) (C:Set (Fin n)) := by
    intro a ha b hb e
    exact ((latestSpec xs (List.mem_toFinset.mp ha)).2.1).symm.trans
      ((congrArg Mark.key e).trans (latestSpec xs (List.mem_toFinset.mp hb)).2.1)
  have sub : C.image (latest xs) ⊆ xs.toFinset := by
    intro z m
    obtain ⟨a,p,rfl⟩ := mem_image.mp m
    exact List.mem_toFinset.mpr (latestSpec xs (List.mem_toFinset.mp p)).1
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image inj,←sum_subset (subset_univ C) (f:=fun a => headroom (xs:=xs) a-d.w.depth)
    (fun a _ ha => by simp [headroom, show a∉names xs from fun q => ha (List.mem_toFinset.mpr q)])]
  exact le_of_eq (sum_congr rfl fun a ha => by rw [headroom,if_pos (List.mem_toFinset.mp ha)])
#print axioms upliftAll
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

