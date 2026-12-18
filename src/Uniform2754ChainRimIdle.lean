import Uniform2754ChainRimCases
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated


open Bands
variable {g : H → Status} {u : ℕ} {E G : Type} [Fintype E] [Fintype G] [DecidableEq G]


variable [DecidableEq D] [DecidableEq E]
    (h : Clear g r b) (B : Finset G)
    (x : Side (D ⊕ E) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)


local notation "row0" => (Assignment.pack B x)
local notation "ts" => (later h row0)
local notation "idle0" => (rest (Function.Embedding.trans (Prod.fst x) (pool h)) ts)

theorem partitionEq : (idle0)ᶜ = (Assignment.support x).image (pool h) ∪ B.image ts := by
  rw [rest,compl_compl]
  ext j
  by_cases c : j.val ∈ Assignment.common r b
  · let n : ↥(Assignment.common r b) := ⟨j.val,c⟩
    have eq : (pool h) n = j := rfl
    rw [←eq,←used h B x n]
    refine ⟨fun hit => mem_union_left _ (mem_image_of_mem _ hit),?_⟩
    intro ht
    rcases mem_union.mp ht with hv|hb
    · obtain ⟨i,hi,e⟩ := mem_image.mp hv
      exact (pool h).injective e ▸ hi
    rw [used h B x n]
    exact mem_union_right _ (image_subset_image (subset_univ B) hb)
  have off : j ∉ (Assignment.support x).image (pool h) := by
    intro hj
    obtain ⟨n,_,rfl⟩ := mem_image.mp hj
    exact c n.property
  rw [mem_union,mem_union,or_iff_right off]
  constructor
  · rintro (ha|hb)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (c (x.1 i).property).elim
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    refine mem_image_of_mem _ (show i ∈ B from ?_)
    by_contra hi
    apply c
    change nextSide (Assignment.common r b) (eligibleLate b) ((row0).2 i) ∈ Assignment.common r b
    rw [readPack,dif_neg hi]
    exact (x.2.1 ⟨i,mem_compl.mpr hi⟩).property
  exact fun hb => .inr (image_subset_image (subset_univ _) hb)

theorem internalSplit : Disjoint ((Assignment.support x).image (pool h)) (B.image ts) := by
  rw [Finset.disjoint_left]
  intro j hj hi
  obtain ⟨n,_,rfl⟩ := mem_image.mp hj
  obtain ⟨i,hi,e⟩ := mem_image.mp hi
  have val : nextSide (Assignment.common r b) (eligibleLate b) ((row0).2 i) = n.val :=
    congrArg Subtype.val e
  rw [readPack,dif_pos hi] at val
  change (x.2.2 ⟨i,hi⟩).val = n.val at val
  exact (mem_sdiff.mp (x.2.2 ⟨i,hi⟩).property).2 (val.symm ▸ n.property)

theorem idleSum (w : darkLabels g r b → ℕ) :
    (∑ j ∈ idle0,w j) = (∑ j,w j) -
      (∑ n ∈ Assignment.support x,w (pool h n)) - (∑ i ∈ B,w (ts i)) := by
  have hj := sum_add_sum_compl idle0 w
  rw [partitionEq h B x,sum_union (internalSplit h B x),sum_image (pool h).injective.injOn,
    sum_image (ts).injective.injOn] at hj
  omega

theorem idleCount :
    (idle0).card = Fintype.card (darkLabels g r b) -
      (Fintype.card (D ⊕ E) + Fintype.card G - (earlyShared x).card) := by
  have hj := idleSum h B x (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_univ,
    supportCard,Fintype.card_coe,card_compl] at hj
  have lim := card_le_univ (whereShared x)
  simp only [Fintype.card_coe,card_compl] at lim
  rw [earlyCount]
  have := card_le_univ B
  omega

#print axioms idleSum
#print axioms idleCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
