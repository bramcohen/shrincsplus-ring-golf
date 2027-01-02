import Uniform2754OrdinaryHistoryProbeOwnerContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
namespace Seam.Assignment
variable {D G N W : Type} [DecidableEq G] [Fintype G]
abbrev Full (D G N W : Type) := (D ↪ N) × (G ↪ N ⊕ W)
abbrev Side (D N W : Type) (B : Finset G) := Owners D (↥(Bᶜ)) (↥B) N W

def pack (B : Finset G) (x : Side D N W B) : Full D G N W :=
  (x.1,⟨fun i => if h : i ∈ B then Sum.inr (x.2.2 ⟨i,h⟩)
    else Sum.inl (x.2.1 ⟨i,mem_compl.mpr h⟩),by
      intro i j he
      dsimp only at he
      split at he <;> split at he
      · exact congrArg Subtype.val (x.2.2.injective (Sum.inr.inj he))
      · contradiction
      · contradiction
      exact congrArg Subtype.val (x.2.1.injective (Sum.inl.inj he))⟩)

def fresh (y : Full D G N W) := univ.filter fun i => ∃ u,y.2 i=Sum.inr u

theorem readPack (B : Finset G) (x : Side D N W B) (i : G) :
    (pack B x).2 i = if h : i ∈ B then Sum.inr (x.2.2 ⟨i,h⟩)
    else Sum.inl (x.2.1 ⟨i,mem_compl.mpr h⟩) := rfl

theorem freshPack (B : Finset G) (x : Side D N W B) : fresh (pack B x)=B := by
  ext i
  rw [fresh,mem_filter]
  by_cases h : i ∈ B <;> simp [readPack,h]

theorem packInj (B : Finset G) : Function.Injective (pack (D:=D) (N:=N) (W:=W) B) := by
  intro x y eq
  have h (i : G) : (pack B x).2 i=(pack B y).2 i := congrArg (fun q => q.2 i) eq
  refine Prod.ext (congrArg (fun z : Full D G N W => z.1) eq) (Prod.ext ?_ ?_)
  · apply Function.Embedding.ext
    intro i
    simpa [readPack,mem_compl.mp i.property] using h i.val
  apply Function.Embedding.ext
  intro i
  simpa [readPack,i.property] using h i.val

theorem packSurj (y : Full D G N W) : ∃ x,pack (fresh y) x=y := by
  have a (i : ↥((fresh y)ᶜ)) : ∃ z,y.2 i.val = Sum.inl z := by
    cases e : y.2 i.val with
    | inl z => exact ⟨z,rfl⟩
    | inr z => exact False.elim (mem_compl.mp i.property (mem_filter.mpr ⟨mem_univ _,z,e⟩))
  have b (i : ↥(fresh y)) : ∃ z,y.2 i.val = Sum.inr z := (mem_filter.mp i.property).2
  choose f hf using a
  choose g hg using b
  let p : ↥((fresh y)ᶜ) ↪ N := ⟨f, fun i j e =>
    Subtype.ext (y.2.injective (by rw [hf i,hf j,e]))⟩
  let q : ↥(fresh y) ↪ W := ⟨g, fun i j e =>
    Subtype.ext (y.2.injective (by rw [hg i,hg j,e]))⟩
  refine ⟨(y.1,p,q),Prod.ext rfl (Function.Embedding.ext fun i => ?_)⟩
  rw [readPack]
  split
  · rename_i h;exact (hg ⟨i,h⟩).symm
  rename_i h;exact (hf ⟨i,mem_compl.mpr h⟩).symm

end Seam.Assignment
end

namespace Seam.Assignment
variable {D G N W : Type} [DecidableEq G] [Fintype G]
  [Fintype D] [Fintype N] [Fintype W] [DecidableEq N] [DecidableEq W]

theorem splitSum (f : Full D G N W → ℚ) :
    (∑ x,f x) = ∑ B : Finset G,∑ y : Side D N W B,f (pack B y) := by
  have h : ∀ x ∈ (univ : Finset (Full D G N W)),fresh x ∈ univ := fun _ _ => mem_univ _
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro B _
  symm
  refine sum_bij (fun y _ => pack B y) (fun y _ =>
    mem_filter.mpr ⟨mem_univ _,freshPack _ _⟩) (fun _ _ _ _ eq => packInj _ eq) ?_ (fun _ _ => rfl)
  intro y hy
  have e := (mem_filter.mp hy).2
  subst B
  obtain ⟨x,hx⟩ := packSurj y
  exact ⟨x,mem_univ _,hx⟩

theorem decompose (f : Full D G N W → ℚ) :
    (∑ x,f x) =
    ∑ B : Finset G,∑ r ∈ range (Fintype.card D+1),
      ∑ y ∈ rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,f (pack B y) := by
  rw [splitSum]
  apply sum_congr rfl
  intro B _
  have h : ∀ y ∈ (univ : Finset (Side D N W B)),(whereShared y).card ∈ range (Fintype.card D+1) :=
    fun y _ => mem_range.mpr (Nat.lt_succ_of_le ((earlyCount y).symm.le.trans (card_le_univ _)))
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro r _
  have e (y : Side D N W B) : mayShare univ y := fun _ _ _ => mem_univ _
  simp only [rows,e,true_and]

end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
