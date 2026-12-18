import Uniform2754OrdinaryHistoryProbeOwnerCount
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


def support (x : Owners D E F N W) : Finset N :=
  univ.image x.1 ∪ univ.image x.2.1

omit [Fintype F] [Fintype W] [Fintype N] [DecidableEq W] [DecidableEq D] [DecidableEq F]
    [DecidableEq E] in
theorem supportCard (x : Owners D E F N W) :
    (support x).card = Fintype.card D + (Fintype.card E - (whereShared x).card) := by
  have meet : univ.image x.1 ∩ univ.image x.2.1 = (whereShared x).image x.2.1 := by
    ext n
    simp only [mem_inter,mem_image,mem_univ,true_and,whereShared,mem_filter]
    constructor
    · rintro ⟨⟨d,hd⟩,e,rfl⟩
      exact ⟨e,⟨d,hd.symm⟩,rfl⟩
    rintro ⟨e,⟨d,hd⟩,rfl⟩
    exact ⟨⟨d,hd.symm⟩,e,rfl⟩
  have h := card_union_add_card_inter (univ.image x.1) (univ.image x.2.1)
  rw [meet,card_image_of_injective _ x.2.1.injective,card_image_of_injective _ x.1.injective,
    card_image_of_injective _ x.2.1.injective,card_univ,card_univ] at h
  have := card_le_univ (whereShared x)
  unfold support
  omega

def extend (V : Finset N) (x : Owners D E F (↥V) W) : Owners D E F N W :=
  (x.1.trans (Function.Embedding.subtype _),x.2.1.trans (Function.Embedding.subtype _),x.2.2)

omit [DecidableEq D] [DecidableEq E] [DecidableEq F] in
theorem restrictRows (V : Finset N) :
    (rows U E F N W r).filter (fun x => support x ⊆ V) =
      (rows U E F (↥V) W r).image (extend V) := by
  ext x
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hx,v⟩
    let a : D ↪ ↥V := ⟨fun d => ⟨x.1 d,v (mem_union_left _ (mem_image_of_mem _ (mem_univ d)))⟩,
      fun _ _ h => x.1.injective (congrArg Subtype.val h)⟩
    let b : E ↪ ↥V := ⟨fun e => ⟨x.2.1 e,v (mem_union_right _ (mem_image_of_mem _ (mem_univ e)))⟩,
      fun _ _ h => x.2.1.injective (congrArg Subtype.val h)⟩
    have same (e : E) (d : D) : b e=a d ↔ x.2.1 e=x.1 d :=
      ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    refine ⟨(a,b,x.2.2),?_,rfl⟩
    refine mem_filter.mpr ⟨mem_univ _,fun e d h => (mem_filter.mp hx).2.1 e d ((same e d).mp h),?_⟩
    simpa only [whereShared,same] using (mem_filter.mp hx).2.2
  rintro ⟨y,hy,rfl⟩
  constructor
  · have same (e : E) (d : D) : (extend V y).2.1 e=(extend V y).1 d ↔ y.2.1 e=y.1 d :=
      ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    refine mem_filter.mpr ⟨mem_univ _,fun e d h => (mem_filter.mp hy).2.1 e d ((same e d).mp h),?_⟩
    simpa only [whereShared,same] using (mem_filter.mp hy).2.2
  intro n hn
  rcases mem_union.mp hn with h|h
  · obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact (y.1 d).property
  obtain ⟨e,_,rfl⟩ := mem_image.mp h
  exact (y.2.1 e).property

#print axioms restrictRows
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
