import Uniform2754ChainRimAssign
import Uniform2754ChainRimLabels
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

theorem used (n : ↥(Assignment.common r b)) :
    n ∈ support x ↔ pool h n ∈ univ.image (x.1.trans (pool h)) ∪
      univ.image (later h (Assignment.pack B x)) := by
  rw [Assignment.support,mem_union,mem_union,reached]
  simp only [mem_image,mem_univ,true_and,Function.Embedding.trans_apply,(pool h).injective.eq_iff]

theorem unusedSupport (j : darkLabels g r b)
    (hj : j ∈ rest (x.1.trans (pool h)) (later h (Assignment.pack B x))) :
    j ∉ (support x).image (pool h) := by
  intro hit
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hit
  exact (mem_compl.mp hj) ((used h B x n).mp hn)

theorem lateCases (g0 : D ⊕ E → Cost) (base : ↥(Assignment.common r b) → ℚ)
    (T : ℚ → Prop) (i : G)
    (both : ∀ d,(x.1 d).val = back r b (Assignment.pack B x) i →
      T (base (x.1 d) * (g0 d).2))
    (single : ∀ n : ↥(Assignment.common r b),n.val = back r b (Assignment.pack B x) i →
      (∀ d,(x.1 d).val ≠ n.val) → T (base n))
    (newer : back r b (Assignment.pack B x) i ∈ Assignment.extra r b → T 1) :
    T (ChainRim.multiplier (support x) (earlyShared x) x.1 (pool h) g0 base
      (later h (Assignment.pack B x) i)) := by
  let j := later h (Assignment.pack B x) i
  have hit : j ∈ univ.image (later h (Assignment.pack B x)) :=
    mem_image_of_mem _ (mem_univ i)
  by_cases old : j.val ∈ Assignment.common r b
  · let n : ↥(Assignment.common r b) := ⟨j.val,old⟩
    have hn : n ∈ support x := (used h B x n).mpr (mem_union_right _ hit)
    change T (ChainRim.multiplier _ _ _ _ _ _ (pool h n))
    rw [multIn _ _ _ _ _ _ n hn]
    by_cases first : ∃ d,x.1 d = n
    · obtain ⟨d,hd⟩ := first
      have shared : d ∈ earlyShared x := (sharedLabels h B x d).mp (by rw [hd];exact hit)
      rw [←hd,ownProd _ _ _ d shared]
      exact both d (congrArg Subtype.val hd)
    rw [plainProd _ _ _ _ (fun d _ e => first ⟨d,e⟩),mul_one]
    exact single n rfl (fun d hd => first ⟨d,Subtype.ext hd⟩)
  have off : j ∉ (support x).image (pool h) := by
    intro z
    obtain ⟨n,_,e⟩ := mem_image.mp z
    apply old
    rw [←e]
    exact n.property
  rw [multOut _ _ _ _ _ _ j off]
  exact newer (mem_sdiff.mpr ⟨(sideRange (commonSub r b) _).mpr
    ⟨(Assignment.pack B x).2 i,rfl⟩,old⟩)

#print axioms lateCases
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
