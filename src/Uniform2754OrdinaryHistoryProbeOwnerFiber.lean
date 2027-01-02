import Uniform2754OrdinaryHistoryOverlap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


abbrev Owners (D E F N W : Type) := (D ↪ N) × (E ↪ N) × (F ↪ W)

def whereShared (x : Owners D E F N W) := univ.filter fun e => ∃ d,x.2.1 e=x.1 d
def mayShare (U : Finset D) (x : Owners D E F N W) := ∀ e d,x.2.1 e=x.1 d → d ∈ U
def rows (U : Finset D) (E F N W : Type) [Fintype E] [Fintype F] [Fintype W] [Fintype N]
    [DecidableEq N] [DecidableEq W] (r : ℕ) : Finset (Owners D E F N W) :=
  univ.filter fun x => mayShare U x ∧ (whereShared x).card=r

def link (p : Layout U B F N W) : E ↪ (D ⊕ ↥(Bᶜ)) :=
  ⟨fun e => if h : e ∈ B then .inl (p.1 ⟨e,h⟩).val else .inr ⟨e,mem_compl.mpr h⟩, by
    intro a b eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact congrArg Subtype.val (p.1.injective (Subtype.ext (Sum.inl.inj eq)))
    · contradiction
    · contradiction
    exact congrArg Subtype.val (Sum.inr.inj eq)⟩

omit [Fintype D] [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq F]
    [DecidableEq N] [DecidableEq W] in
theorem linkEq (p : Layout U B F N W) (e : E) :
    link p e = if h : e ∈ B then .inl (p.1 ⟨e,h⟩).val else .inr ⟨e,mem_compl.mpr h⟩ := rfl

def emit (p : Layout U B F N W) : Owners D E F N W :=
  (⟨fun d => p.2.1 (.inl d),fun _ _ h => Sum.inl.inj (p.2.1.injective h)⟩,
    (link p).trans p.2.1,p.2.2)

omit [Fintype D] [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq F]
    [DecidableEq N] [DecidableEq W] in
theorem linked (p : Layout U B F N W) (e : E) (d : D) :
    (emit p).2.1 e=(emit p).1 d ↔ ∃ h : e ∈ B,(p.1 ⟨e,h⟩).val=d := by
  change p.2.1 (link p e)=p.2.1 (.inl d) ↔ _
  rw [p.2.1.injective.eq_iff]
  by_cases k : e ∈ B <;> simp [linkEq,k]

omit [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq F]
    [DecidableEq W] in
theorem shared (p : Layout U B F N W) : whereShared (emit p)=B := by
  ext e
  simp only [whereShared,mem_filter,mem_univ,true_and,linked]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

omit [Fintype D] [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq F]
    [DecidableEq N] [DecidableEq W] in
theorem emitInj : Function.Injective (emit (U:=U) (B:=B) (F:=F) (N:=N) (W:=W)) := by
  intro p q h
  have x (d : D) : p.2.1 (.inl d)=q.2.1 (.inl d) := congrArg (fun a => a.1 d) h
  have y (e : E) : p.2.1 (link p e)=q.2.1 (link q e) := congrArg (fun a => a.2.1 e) h
  have m : p.2.1=q.2.1 := by
    apply Function.Embedding.ext
    rintro (d|e)
    · exact x d
    simpa [linkEq,mem_compl.mp e.property] using y e.val
  refine Prod.ext ?_ (Prod.ext m (congrArg (fun a => a.2.2) h))
  apply Function.Embedding.ext
  intro e
  have he := y e.val
  rw [m] at he
  have s := q.2.1.injective he
  exact Subtype.ext (by simpa [linkEq,e.property] using s)

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


omit [DecidableEq D] [DecidableEq F] in
theorem count (U : Finset D) (E F N W : Type) [Fintype E] [Fintype F] [Fintype W] [Fintype N]
    [DecidableEq E] [DecidableEq N] [DecidableEq W] (r : ℕ) :
    (rows U E F N W r).card = U.card.choose r * (Fintype.card E).descFactorial r *
      (Fintype.card N).descFactorial (Fintype.card D + (Fintype.card E - r)) *
      (Fintype.card W).descFactorial (Fintype.card F) := by
  apply Nat.le_antisymm
  · exact overlapBound U r _ (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  rw [←layoutCount,←Fintype.card_coe]
  let f : All U E F N W r → ↥(rows U E F N W r) := fun p =>
    ⟨emit p.2,mem_filter.mpr ⟨mem_univ _,fun e d eq => by
      obtain ⟨h,rfl⟩ := (linked p.2 e d).mp eq
      exact (p.2.1 ⟨e,h⟩).property, by
        rw [shared]
        exact (mem_powersetCard.mp p.1.property).2⟩⟩
  apply Fintype.card_le_of_injective f
  rintro ⟨b,p⟩ ⟨c,q⟩ eq
  have e : emit p=emit q := congrArg Subtype.val eq
  have k : b=c := Subtype.ext ((shared p).symm.trans
    ((congrArg whereShared e).trans (shared q)))
  subst c
  rw [emitInj e]

end Seam.Assignment
end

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

end Seam.Assignment
end

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


omit [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W] [DecidableEq W] [DecidableEq N]
    [DecidableEq D] [DecidableEq F] [DecidableEq E] in
theorem extendInj (V : Finset N) : Function.Injective (extend (D:=D) (E:=E) (F:=F) (W:=W) V) := by
  intro x y e
  refine Prod.ext (Function.Embedding.ext fun i => Subtype.ext ?_) (Prod.ext
    (Function.Embedding.ext fun j => Subtype.ext ?_) (congrArg (fun a => a.2.2) e))
  · exact congrArg (fun a => a.1 i) e
  exact congrArg (fun a => a.2.1 j) e

omit [DecidableEq D] [DecidableEq F] in
theorem weighted (U : Finset D) (E F W : Type) [Fintype E] [Fintype F] [Fintype W]
    [DecidableEq E] [DecidableEq W] (r : ℕ) (g : Finset N → ℚ) :
    let m := Fintype.card D + (Fintype.card E - r)
    (∑ x ∈ rows U E F N W r, g (support x)) =
      ((U.card.choose r * (Fintype.card E).descFactorial r *
        m.factorial * (Fintype.card W).descFactorial (Fintype.card F) : ℕ) : ℚ) *
        ∑ V ∈ powersetCard m (univ : Finset N),g V := by
  intro m
  have card (x) (hx : x ∈ rows U E F N W r) : (support x).card=m := by
    rw [supportCard,(mem_filter.mp hx).2.2]
  have range : ∀ x ∈ rows U E F N W r,support x ∈ powersetCard m univ :=
    fun x hx => mem_powersetCard.mpr ⟨subset_univ _,card x hx⟩
  rw [←sum_fiberwise_of_maps_to range,mul_sum]
  apply sum_congr rfl
  intro V hv
  have c := (mem_powersetCard.mp hv).2
  have eq : ((rows U E F N W r).filter fun x => support x=V)=
      (rows U E F N W r).filter (fun x => support x ⊆ V) := by
    apply filter_congr
    intro x hx
    exact ⟨fun e => e.le,fun h => eq_of_subset_of_card_le h ((card x hx).trans c.symm).symm.le⟩
  rw [show (∑ x ∈ (rows U E F N W r).filter (fun x => support x=V),g (support x)) =
      ∑ _ ∈ (rows U E F N W r).filter (fun x => support x=V),g V from
        sum_congr rfl (fun _ h => congrArg g (mem_filter.mp h).2),
      sum_const,nsmul_eq_mul,eq,restrictRows,card_image_of_injective _ (extendInj V),
      count,Fintype.card_coe,c]
  simp only [m,Nat.descFactorial_self]

end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
