import Uniform2754ChainRepairGapHoles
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
open Forest
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
variable (d : Plan n k r j i y xs)
def ordinarySets (R : ℕ) := (slotsHere d.w.width d.w.depth).powerset.filter
  (Forest.minimal d.w.width d.w.depth R)
def gapStarts (R : ℕ) := Icc (0:ℤ) (d.w.width*size d.w.depth-R)
def residualRun (R : ℕ) (a : ℤ) (x : Ticket) (z : Bucket n) :=
  d.beginAt x z ∧ freeRun d.frame (Event.tapes k z) (j+12) d.w.depth R d.w.width a

theorem gapRoot {x : Ticket} {z : Bucket n} (h : d.beginAt x z) :
    Many.roots d.frame (Event.tapes k z) (j+12) (46-(j+12)) d.w.width := by
  obtain ⟨_,_,e,pc,_⟩ := h
  obtain ⟨as,bs,s,_⟩ := pc.2
  obtain ⟨v,hv,m,q⟩ := subFrame s d.w.offset d.w.width d.w.left d.w.inside d.w.right
  unfold frame adjusted
  rw [←e,sameFrame hv m]
  exact q

theorem smallCover (R : ℕ) {x : Ticket} {z : Bucket n} (h : d.beginAt x z) :
    (∃ S∈d.ordinarySets R,d.permit S x z) ∨ ∃ a∈d.gapStarts R,d.residualRun R a x z := by
  rcases minimalOrFree d.frame (Event.tapes k z) (j+12) d.w.depth R d.w.width with e|e
  · obtain ⟨S,sub,q⟩ := e
    have t : S⊆slotsHere d.w.width d.w.depth := sub.trans (filter_subset ..)
    exact Or.inl ⟨S,mem_filter.mpr ⟨mem_powerset.mpr t,q⟩,h,
      shrinkLicense (assignSlots d.w.inside d.w.space) sub⟩
  obtain ⟨a,q⟩ := e
  exact Or.inr ⟨a,mem_Icc.mpr ⟨q.1,le_sub_iff_add_le.mpr q.2.1⟩,h,q⟩

def residualPrice (R : ℕ) :=
  ∑ a ∈ d.gapStarts R,avg fun x => probability (d.residualRun R a x)

theorem smallPriced (R : ℕ) (V : Finset Spot → ℚ)
    (bound : ∀ S∈d.ordinarySets R,avg (fun x => probability (d.permit S x)) ≤ d.mass S * V S) :
    avg (fun x => probability (d.beginAt x)) ≤
      (∑ S∈d.ordinarySets R,d.mass S * V S) + d.residualPrice R := by
  have sw {A J : Type} [Fintype A] (D : Finset J) (f : J → A → ℚ) :
      avg (fun x => ∑ j∈D,f j x) = ∑ j∈D,avg (f j) := by unfold avg;rw [sum_comm,sum_div]
  refine le_trans ?_ (add_le_add (sum_le_sum bound) (le_refl (d.residualPrice R)))
  unfold residualPrice probability
  simp_rw [← sw, ← avgPlus]
  refine avgMono fun x => avgMono fun z => ?_
  have nn (P : Prop) : 0 ≤ Masks.ind P := by unfold Masks.ind;split <;> norm_num
  by_cases h : d.beginAt x z
  · rw [show Masks.ind (d.beginAt x z) = 1 from if_pos h]
    rcases d.smallCover R h with ⟨S,m,t⟩|⟨a,m,t⟩
    · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => nn _)
      exact le_trans (le_of_eq (show 1=Masks.ind (d.permit S x z) from (if_pos t).symm))
        (single_le_sum (f:=fun S => Masks.ind (d.permit S x z)) (fun _ _ => nn _) m)
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => nn _) ?_
    exact le_trans (le_of_eq (show 1=Masks.ind (d.residualRun R a x z) from (if_pos t).symm))
      (single_le_sum (f:=fun a => Masks.ind (d.residualRun R a x z)) (fun _ _ => nn _) m)
  rw [show Masks.ind (d.beginAt x z)=0 from if_neg h]
  exact add_nonneg (sum_nonneg fun _ _ => nn _) (sum_nonneg fun _ _ => nn _)
#print axioms smallPriced
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

