import Alias29PinEndMature
import Alias29PinEndSimple
import Alias29PinEndWindow
import Alias29PinAllLive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Paired Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8300
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
    {x : H → X × Column} {r : H → Run} {R : Ranks H} {b : Column} {l : Rows H}
theorem marksCorrect (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    (sub : ∀ j, (x j).1 ∈ S j) (runs : ∀ j, Models8 (p (x j).1) w (r j))
    (e : exactRows (fun j => completePath (p (x j).1) (x j).2) (completePath w b) R l) :
    let o := labels (indexed l e.keys) (stamped w l)
    ∀ j, bandValid (g j) (r j) (o j) ∧ mature (g j) (r j) (o j) ∧
      x j ∈ bandBox p w (S j) (r j) (o j) ∧
      (Affects (realize ((p (x j).1).site 44) (x j).2) (realize (w.site 44) b) → o j=none) := by
  let f := indexed l e.keys
  intro o j
  have fit : ((r j).atSlot 0).central=(g j).live :=
    Bool.eq_iff_iff.mpr ((center8 (runs j)).symm.trans ((old j).1 _ (sub j)))
  have a := endAge (old j) (sub j) (runs j)
  by_cases z : ∃ i, f i=j
  · obtain ⟨i,rfl⟩ := z
    have u : o (f i)=some (stamped w l i) := f.injective.extend_apply _ _ _
    rw [u]
    have dark : r (f i)=.dark := by
      apply silent8 (runs _)
      refine ⟨trivial,fun n hn => ?_⟩
      rw [←extSlot _ _ (x (f i)).2 b hn]
      exact (e.free i).1 n hn
    refine ⟨⟨(runs _).1,fit,?_⟩,⟨a,?_⟩,?_,?_⟩
    · rintro z q
      rw [←Option.some.inj q]
      exact ⟨dark,by unfold stamped letter; simp only;omega⟩
    · intro z q
      rw [←Option.some.inj q]
      exact markAge e i (old _) (sub (f i)) rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨sub _,mem_univ _⟩,stampHit e i⟩
    intro h
    exact (allFree (lastMark (e.active i) (List.get_mem _ i.2)) i.1.isLt h).elim
  have u : o j=none := Function.extend_apply' _ _ _ z
  rw [u]
  exact ⟨⟨(runs j).1,fit,fun _ q => nomatch q⟩,⟨a,fun _ q => nomatch q⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,mem_univ _⟩,fun _ => rfl⟩
#print axioms marksCorrect
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
