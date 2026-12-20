import Uniform2754IncompleteTerminalSeed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
variable {T F U : Finset (Fin n)}

def isCenter (T F : Finset (Fin n)) (i : ↥(T ∪ F)) := decide (i.val ∈ T)

theorem counts (sep : Disjoint T F) :
    Partial.heads (isCenter T F) = T.card ∧ Partial.edges (isCenter T F) = F.card := by
  let S := univ.filter fun i : ↥(T ∪ F) => i.val ∈ T
  have eq : S.image Subtype.val = T := by
    ext i
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    intro hi
    exact mem_image.mpr ⟨⟨i,mem_union_left _ hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  have card : S.card = T.card :=
    (card_image_of_injective S Subtype.val_injective).symm.trans (congrArg Finset.card eq)
  have f : isCenter T F = GuardTile.flags S := by
    funext i
    simp [GuardTile.flags,S,isCenter]
  rw [f,(GuardTile.splitFlags S).1,(GuardTile.splitFlags S).2,card,Fintype.card_coe,
    card_union_of_disjoint sep]
  omega

theorem rateProduct (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (sep : Disjoint T F) (sub : U ⊆ F) :
    ∏ i ∈ T ∪ F, guardRate p B U T i = scale (p (44-B)) F.card U.card := by
  rw [prod_union sep,prod_eq_one (s:=T) (f:=guardRate p B U T)
    (fun i hi => by simp [guardRate,hi]),one_mul,←prod_sdiff sub]
  have plain (i : Fin n) (hi : i ∈ F \ U) :
      guardRate p B U T i = ((p (44-B)).1 : ℚ) := by
    obtain ⟨m,z⟩ := mem_sdiff.mp hi
    simp [guardRate,quoteAt,z,show i ∉ T from fun h => disjoint_left.mp sep h m]
  have tag (i : Fin n) (hi : i ∈ U) :
      guardRate p B U T i = ((p (44-B)).2 : ℚ) := by
    simp [guardRate,quoteAt,hi,show i ∉ T from fun h => disjoint_left.mp sep h (sub hi)]
  rw [prod_congr rfl plain,prod_congr rfl tag,prod_const,prod_const,card_sdiff_of_subset sub]
  rfl

#print axioms counts
#print axioms rateProduct
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
