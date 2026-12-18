import Uniform2754ChainRepairPost
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
namespace Post
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
variable {team : Fin 4 → H}
variable {x : H → X × Column} {r : H → Run} {b : Column} {l : Rows H}

theorem selected (old : ∀ j, ∀ x ∈ S j, (p x).site 36=w.site 36 ↔ (g j).live=true)
    (plain : ∀ j,g j=.pending ∨ g j=.centered)
    (sub : ∀ j, (x j).1 ∈ S j)
    (e : Sealed w (fun j => p (x j).1) b (fun j => (x j).2) R l team) :
    ∃ t : Whole H, valid w R g t ∧ x ∈ t.winning p w S b ∧
      (∀ j,(g j).live=true ∨ j∈t.used) := by
  choose run runs using fun j => classify8 (p (x j).1) w
  let s := univ.image team
  have u : s.card≤4 := card_image_le.trans (by simp)
  have h : Guard (fun j : ↥s => realize ((p (x j.val).1).site 44) (x j.val).2)
      (realize (w.site 44) b) :=
    (Masks.splitGuard _ _).mpr fun d => ⟨⟨team d,mem_image_of_mem _ (mem_univ _)⟩,e.team d⟩
  have f (j) (m : j∈s) :
      Affects (realize ((p (x j).1).site 44) (x j).2) (realize (w.site 44) b) := by
    obtain ⟨d,_,rfl⟩ := mem_image.mp m
    exact Masks.suppliesAffects (e.team d)
  let t : Whole H := ⟨run,labels (indexed l e.keys) (stamped w l),s⟩
  have z := marksCorrect old sub runs e
  have effects (j) (v : j ∈ s) := endEffect (runs j) (f j v)
  have good : t.fits g := ⟨fun j => (z j).1,fun j v =>
    ⟨(z j).2.2.2 (f j v),(effects j v).1⟩⟩
  have bound : ∑ i, counts l i ≤ Fintype.card H := by
    simpa [counts,Slot,Fintype.card_sigma] using Fintype.card_le_of_injective _ e.keys
  refine ⟨t,⟨fun j => (z j).2.1,good,u,?_,l,indexed l e.keys,e.layout,
    e.paid runs,rfl,bound⟩,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩,?_⟩
  · intro j
    exact statusAge (good.1 j) (plain j)
  · intro j
    rw [Whole.space]
    split
    · rename_i v
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,(effects j v).2⟩,mem_univ _⟩
    exact (z j).2.2.1
  intro j
  by_cases live : (g j).live=true
  · exact Or.inl live
  refine Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩)
  by_cases paid : (run j).toll=1
  · exact Or.inl paid
  have off : ((run j).atSlot 0).central≠true := fun q => live ((good.1 j).2.1.symm.trans q)
  have dark : run j=.dark := by
    cases z : run j <;> rw [z] at off paid <;>
      simp [Run.toll,Run.atSlot,Event.central] at off paid ⊢
    split_ifs at off <;> first | contradiction | omega
  rcases e.active j with ⟨d,m⟩|⟨d,y,v,rfl⟩|⟨d,rfl⟩
  · have a := (runs j).2 _ d.isLt
    rw [dark] at a
    exact (m a).elim
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp v
    have hit : t.marks ((l d).get i).key=some (stamped w l ⟨d,i⟩) :=
      (indexed l e.keys).injective.extend_apply (fun j => some (stamped w l j)) (fun _ => none) ⟨d,i⟩
    exact Or.inr (Or.inl (by rw [hit];rfl))
  exact Or.inr (Or.inr ⟨mem_image_of_mem _ (mem_univ _),dark⟩)
#print axioms selected
end Post
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
