import Uniform2754ChainRepairSealed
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
theorem marksCorrect (old : ∀ j, ∀ x ∈ S j, (p x).site 36=w.site 36 ↔ (g j).live=true)
    (sub : ∀ j, (x j).1 ∈ S j) (runs : ∀ j, Models8 (p (x j).1) w (r j))
    (e : Sealed w (fun j => p (x j).1) b (fun j => (x j).2) R l team) :
    let o := labels (indexed l e.keys) (stamped w l)
    ∀ j, bandValid (g j) (r j) (o j) ∧ (∀ e,o j=some e → stamp w e) ∧
      x j ∈ bandBox p w (S j) (r j) (o j) ∧
      (Affects (realize ((p (x j).1).site 44) (x j).2) (realize (w.site 44) b) → o j=none) := by
  let f := indexed l e.keys
  intro o j
  have fit : ((r j).atSlot 0).central=(g j).live :=
    Bool.eq_iff_iff.mpr ((center8 (runs j)).symm.trans (old j _ (sub j)))
  by_cases z : ∃ i, f i=j
  · obtain ⟨i,rfl⟩ := z
    have u : o (f i)=some (stamped w l i) := f.injective.extend_apply _ _ _
    rw [u]
    have dark : r (f i)=.dark := by
      apply silent8 (runs _)
      refine ⟨trivial,fun n hn => ?_⟩
      rw [←extSlot _ _ (x (f i)).2 b hn]
      exact lastSilent (e.outer i) i.1.isLt n hn
    refine ⟨⟨(runs _).1,fit,?_⟩,?_,?_,?_⟩
    · rintro z q
      rw [←Option.some.inj q]
      exact ⟨dark,by unfold stamped letter; simp only;omega⟩
    · intro z q
      rw [←Option.some.inj q]
      obtain ⟨h1,h2,h3⟩ := e.markers i.1 _ (List.get_mem _ i.2)
      exact ⟨i.1,_,h1,_,h3.1,h2,rfl⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨sub _,mem_univ _⟩,e.hit i⟩
    intro h
    exact (allFree (e.outer i) i.1.isLt h).elim
  have u : o j=none := Function.extend_apply' _ _ _ z
  rw [u]
  exact ⟨⟨(runs j).1,fit,fun _ q => nomatch q⟩,(fun _ q => nomatch q),
    mem_product.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,mem_univ _⟩,fun _ => rfl⟩

#print axioms marksCorrect
end Post
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
