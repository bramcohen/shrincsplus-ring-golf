import Uniform2754ChainRepairFourBox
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


namespace Coins

namespace Forty
open PhysicalRanks Paired
variable {A T G H L : Finset (Fin n)} {r : Fin n → Run} {F : Assign n}

def faces (r : Fin n → Run) (L : Finset (Fin n)) := fun j : ↥L => ((r j.val).atSlot 3).live

theorem facesCount (p : r∈traces A) (u : G⊆final r) (v : H⊆T \ A) :
    Reentry.Partial.heads (faces r (G∪H))=G.card ∧ edges (faces r (G∪H))=H.card := by
  have e : Reentry.Partial.heads (faces r (G∪H))=G.card := by
    refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro i h
      rcases mem_union.mp i.property with m|m
      · exact m
      exact False.elim ((mem_sdiff.mp (v m)).2 ((bothTraced p).2
        (finalTrue.mpr (mem_filter.mp h).2)))
    intro i h
    exact ⟨⟨i,mem_union_left _ h⟩,mem_filter.mpr ⟨mem_univ _,finalTrue.mp (u h)⟩,rfl⟩
  have d : Disjoint G H := disjoint_sdiff.mono (u.trans (bothTraced p).2) v
  have t : Reentry.Partial.heads (faces r (G∪H))+edges (faces r (G∪H))=G.card+H.card := by
    rw [Reentry.Partial.heads,edges,card_filter_add_card_filter_not,card_univ,Fintype.card_coe,card_union_of_disjoint d]
  exact ⟨e,by omega⟩

theorem combined (A : Finset (Fin n)) (r : Fin n → Run) :
    (∏ i,front A r i)=(2^46:ℚ)^n * shares A r := by
  have p (i) : front A r i=2^46*(if i∈A then directMass (r i) 1 else 1) := by
    by_cases j : i∈A <;> simp [front,directMass,j,div_eq_mul_inv]
  simp only [p,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ←prod_filter,filter_mem_eq_inter,univ_inter,shares]

theorem countBound (p : r∈traces A) (u : G⊆final r) (v : H⊆T \ A)
    (h : G.card+H.card≤4) :
    (∑ b,((winners w T A r (G∪H) F b).card:ℚ)) ≤
       1020^(n+1)*(2^46:ℚ)^n * shares A r * Visits.unitFee G.card H.card := by
  let L := G∪H
  have e : Fintype.card ↥L ≤ 4 :=
    by rw [Fintype.card_coe]; exact (card_union_le _ _).trans h
  have k := priceWitness L (fun _ => extractSite play) (box w T A r L F)
    (localPrice A r L) (w.site 44) (faces r L)
    (fun j y => capOn p j.property y) (fun _ j => capOff p j)
  have q (a : Fin n → Seed × PhysicalRanks.Column) :
      (∑ b : PhysicalRanks.Column, if success w L a b then (1:ℚ) else 0) =
      1020 * fraction (w.site 44) (observe L (fun _ => extractSite play) a) := by
    rw [PhysicalRanks.fraction,Masks.pass,mul_sum]
    apply sum_congr rfl
    intro b _
    rw [←mul_assoc,PhysicalRanks.uniform,show (1020:ℚ)*(1/1020)=1 by norm_num,one_mul]
    rfl
  change (∑ b,((winners w T A r L F b).card:ℚ)) ≤ _
  simp only [winners,←sum_boole]
  rw [sum_comm]
  simp_rw [q,←mul_sum]
  refine (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℚ)≤1020)).trans (le_of_eq ?_)
  simp only [localPrice,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←prod_filter,
    filter_mem_eq_inter,univ_inter,prod_subtype L (fun _ => Iff.rfl),combined]
  have m := mergedJoint (faces r L) e
  obtain ⟨a,b⟩ := facesCount p u v
  change Reentry.Partial.heads (faces r L)=G.card at a
  change edges (faces r L)=H.card at b
  rw [a,b] at m
  rw [Visits.unitFee,if_pos h,←m,pow_succ (1020:ℚ) n]
  have eq (h a b c d j : ℚ) : h * (((a * b) * c * d) * j)= d * h * a * b * (c * j) := by ring
  exact eq 1020 ((2^46:ℚ)^n) (shares A r) (∏ j : ↥L, volume ((r j.val).atSlot 3).live) (1020^n) (Reentry.Partial.jointPrice (faces r L))
#print axioms countBound
end Forty
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

