import Alias29PinAllLive
import Alias29PinEndReady
import Alias29PinAllPass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Paired Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 9600
section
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

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
    {x : H → X × Column} {r : H → Run} {R : Ranks H} {b : Column} {l : Rows H}
def Whole.possible (t : Whole H) (w : Path) (R : Ranks H) (g : H → Status) :=
  t.fits g ∧ t.team.card ≤ 4 ∧ (∀ j, mature (g j) (t.run j) (t.marks j)) ∧
  ∃ (l : Rows H) (f : Slot l ↪ H), pattern l ∈ layouts (counts l) ∧
    (∀ i, counts l i=0 ↔ paid8 t.run R i) ∧ t.marks=labels f (stamped w l) ∧
    ∑ i, counts l i ≤ Fintype.card H
theorem wholePick (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j))
    (sub : ∀ j, (x j).1 ∈ S j)
    (e : exactRows (fun j => completePath (p (x j).1) (x j).2) (completePath w b) R l)
    (q : Guard (fun j => realize ((p (x j).1).site 44) (x j).2) (realize (w.site 44) b)) :
    ∃ t : Whole H, t.possible w R g ∧ x ∈ t.winning p w S b := by
  choose run runs using fun j => classify8 (p (x j).1) w
  obtain ⟨s,u,h,f⟩ := fourGuard q
  let t : Whole H := ⟨run,labels (indexed l e.keys) (stamped w l),s⟩
  have z := marksCorrect old sub runs e
  have effects (j) (v : j ∈ s) := endEffect (runs j) (f j v)
  have good : t.fits g := ⟨fun j => (z j).1,fun j v =>
    ⟨(z j).2.2.2 (f j v),(effects j v).1⟩⟩
  refine ⟨t,⟨good,u,fun j => (z j).2.1,l,indexed l e.keys,e.layout.1,
    paidLayout runs e,rfl,e.bound⟩,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩⟩
  intro j
  rw [Whole.space]
  split
  · rename_i v
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,(effects j v).2⟩,mem_univ _⟩
  exact (z j).2.2.1
#print axioms wholePick
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
