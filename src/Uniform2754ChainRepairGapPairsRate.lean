import Uniform2754ChainRepairGapPairs
import Uniform2754ChainRepairGapExactScale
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


namespace Grouped
open GapEdges
variable {j : ℕ} {I J : Type} [DecidableEq J]
    {S : Finset I} {L : I → Instance n j} {H : Finset J}
    {v : J → Fin n → ℚ} {m : J → ℚ} {link : I → J}

def pairRate (a : Shape) (w : Finset Spot) (K : ℕ) (M : ℕ → ℚ) (b : ℕ) :=
  (1/2:ℚ)^(∑ z∈w,(10-(fromTile a.marks w z).1)) *
    (if K ≤ (a.marks.toFinset\w).card+b then M ((a.marks.toFinset\w).card+b) else 0)

theorem pairRateNN (a : Shape) (w : Finset Spot) (K : ℕ) {M : ℕ → ℚ}
    (nn : ∀ h,0 ≤ M h) (b : ℕ) : 0 ≤ pairRate a w K M b := by
  unfold pairRate
  refine mul_nonneg (by positivity) ?_
  split
  · exact nn _
  exact le_rfl

def Prefix.restrict (e : Prefix S L H v m link) {D : Finset I} (h : D ⊆ S) :
    Prefix D L H v m link where
  sent _ p := e.sent _ (h p)
  unique := fun _ a _ b d => e.unique (h a) (h b) d
  nn := e.nn
  lo := e.lo
  rates := e.rates
  source _ p := e.source _ (h p)
  priced _ p := e.priced _ (h p)
  scaled _ p := e.scaled _ (h p)

theorem Prefix.matchRate (e : Prefix S L H v m link) {a : Shape} (same : agrees S L a)
    {w : Finset Spot} (ident : ∀ t∈S,GapEdges.seen (L t).listed=w)
    {M : ℕ → ℚ} {C : ℚ} (nc : 0 ≤ C) (nn : ∀ h,0 ≤ M h)
    (roll : ∀ b,RawGroups.rollup H v m b ≤ C*M b) (K b : ℕ) :
    raised S L K b ≤ C * pairRate a w K M b := by
  by_cases h : S.Nonempty
  · obtain ⟨t,ht⟩ := h
    have r := GapEdges.plan (L t).d
    have sh (a₁ : I) (h₁ : a₁∈S) : (L a₁).listed.map forget=a.marks := (same a₁ h₁).2.2.2
    have p : groups S L={code (L t).listed} := by
      ext u
      rw [groups,mem_image,mem_singleton]
      constructor
      · rintro ⟨x,m,rfl⟩
        obtain ⟨i,hi,rfl⟩ := mem_image.mp m
        exact GapEdges.classify (GapEdges.plan (L i).d) r
          ((same i hi).2.2.2.trans (sh t ht).symm) ((ident i hi).trans (ident t ht).symm)
      rintro rfl
      exact ⟨_,mem_image_of_mem _ ht,rfl⟩
    refine (e.raisedBound K b).trans ?_
    have k : (a.marks.toFinset\w).card=(code (L t).listed).degree := by
      rw [←ident _ ht,←sh t ht,←r.firsts,card_image_of_injOn r.headInj]
      rfl
    have z : (code (L t).listed).bits=(∑ u∈w,(10-(fromTile a.marks w u).1)) := by
      rw [←ident _ ht,←sh t ht]
      exact r.bits
    rw [portion,p,sum_singleton,pairRate,k,z]
    split
    · rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (roll _) (by positivity)
    rw [mul_zero,mul_zero]
  rw [not_nonempty_iff_eq_empty.mp h,raised,sum_empty]
  exact mul_nonneg nc (pairRateNN _ _ _ nn _)
#print axioms Prefix.matchRate
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

