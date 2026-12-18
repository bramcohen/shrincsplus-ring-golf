import Uniform2754ChainRadiusProofLateFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

open Pilot PairMenu
theorem partitionFacts {N : Type} [DecidableEq N] {fee : N → ℚ} {age : N → ℕ}
    {S : Finset N} {cs : List Assignment.Block} (h : Assignment.Partition fee age S cs) :
    occupancy cs = S.card ∧ ages cs = ∑ i ∈ S,age i ∧
    PairMenu.factor cs = ∏ i ∈ S, fee i := by
  induction h with
  | empty => simp [occupancy,ages,PairMenu.factor]
  | @step X Y a b cs d aa bb _ ih =>
    have x : ∑ i ∈ X,age i = X.card*b := by
      rw [sum_congr rfl bb,sum_const,smul_eq_mul]
    have y : ∏ i ∈ X,fee i = a^X.card := by
      rw [prod_congr rfl aa,prod_const]
    rw [card_union_of_disjoint d,sum_union d,prod_union d,x,y,←ih.1,←ih.2.1,←ih.2.2]
    simp [occupancy,ages,PairMenu.factor]

theorem classifyAll (g t : Fin 3 → Status) (S : Finset (Fin 3)) :
    occupancy (blockList 0 g t S) = S.card ∧
    ages (blockList 0 g t S) = ∑ i : ↥S, ageAt (t i.val) ∧
    PairMenu.factor (blockList 0 g t S) = ∏ i : ↥S, (unitsAt 0 (g i.val):ℚ) / 2048 := by
  have cover (i : ↥S) (_ : i ∈ (univ : Finset (↥S))) :
      ((unitsAt 0 (g i.val):ℚ) / 2048, ageAt (t i.val)) ∈ keys := by
    have a : unitsAt 0 (g i.val) ∈ [1,2,4,8] := by
      cases g i.val <;> simp only [unitsAt] <;> (try split_ifs) <;> decide
    have z : ageAt (t i.val) ∈ [0,1] := by
      unfold ageAt
      split <;> first | decide | split <;> decide
    have ok : ∀ x ∈ [1,2,4,8],∀ y ∈ [0,1],((x:ℕ)/ (2048:ℚ),y) ∈ keys := by
      intro x hx y hy
      simp at hx hy
      rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl <;> decide +kernel
    exact ok _ a _ z
  have h := partitionFacts (classify (fun i : ↥S => (unitsAt 0 (g i.val):ℚ)/2048)
    (fun i => ageAt (t i.val)) univ keys (by decide +kernel) cover)
  simpa only [card_univ,Fintype.card_coe,blockList] using h

variable {g3 : Fin 3 → Status} {r3 : Fin 3 → Choice}
local notation "U" => afterwards 7 g3 defer r3
local notation "S3" => (univ \ Cohorts.live U)

def weight3 (g3 : Fin 3 → Status) (r3 : Fin 3 → Choice) :=
  ∏ i : ↥(univ \ Cohorts.live (afterwards 7 g3 defer r3)), unitsAt 0 (g3 i.val)

theorem allFamilies (dom : Paired.History2754Arrival.domain 7 g3)
    (live : (Cohorts.live U).card = 1) (muted : (mutedSet r3).card = 0)
    (shared : base3 g3 r3 .shared = 2) : Family g3 r3 (weight3 g3 r3) := by
  have cnt : (S3).card=2 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,live]
  have two : base3 g3 r3 .count=2 := (count_eq _ _).trans cnt
  have c : sharedSet r3 S3 = S3 := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    rw [cnt,←shared_stat (r:=r3) (g:=g3) (d:=0) U S3]
    exact shared.ge
  have eq : (head3 r3 (base3 g3 r3) 0).ctx.blocks = blockList 0 g3 U S3 := by
    unfold head3 base3
    rw [←cell_eq]
    change blockList 0 g3 U (sharedSet r3 S3) = _
    rw [c]
  obtain ⟨a,b,f⟩ := classifyAll g3 U S3
  refine ⟨dom,live,muted,two,shared,?_,?_,?_⟩
  · rw [eq,b]
    exact age_stat _ _
  · rw [eq,a,cnt]
  rw [eq,f,prod_div_distrib,prod_const,card_univ,Fintype.card_coe,cnt]
  unfold weight3
  rw [Nat.cast_prod]
  ring

theorem unmutedTotal (u : ℕ) (dom : Paired.History2754Arrival.domain 7 g3)
    (live : 1 ≤ (Cohorts.live U).card) (muted : (mutedSet r3).card = 0) :
    total8 U u (radiusPrice 0 {0} g3 r3) ≤
      weight3 g3 r3 * (1343216174905402685216298061504902100:ℚ) / 2^180 := by
  have sub : base3 g3 r3 .shared ≤ 3-(Cohorts.live U).card := by
    unfold base3
    rw [shared_stat]
    have h : (sharedSet r3 S3).card ≤ (S3).card := card_le_card (filter_subset _ _)
    rwa [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at h
  by_cases small : base3 g3 r3 .shared ≤ 1
  · rw [Sparse.totalEmpty u dom (by decide) (by decide) (by rw [muted];decide) small]
    positivity
  exact familyTotal (allFamilies dom (by omega) muted (by omega)) u

#print axioms unmutedTotal

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
