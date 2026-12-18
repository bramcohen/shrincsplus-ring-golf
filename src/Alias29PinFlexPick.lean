import Alias29PinAllTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
def stamp (w : Path) (e : Pin) := ∃ d : Fin 8,∃ j ≤ 8-d.val,∃ x : ℤ,
  0 ≤ x ∧ x ≤ size j/2 ∧ e=letter w d (j,x)
def valid (w : Path) (R : Ranks H) (g : H → Status) (t : Whole H) :=
  (∀ j e,t.marks j=some e → stamp w e) ∧ t.possible w R g
theorem statusAge {s : Status} {r : Run} {o : Option Pin}
    (v : bandValid s r o) (h : s=.pending ∨ s=.centered) : mature s r o := by
  rcases h with rfl|rfl
  · exact ⟨fun _ => trivial,fun _ _ => trivial⟩
  have a := v.2.1
  constructor
  · intro l
    rw [farStart l] at a
    contradiction
  intro z l
  rw [(v.2.2 z l).1] at a
  contradiction
variable {x : H → X × Column} {r : H → Run} {b : Column} {l : Rows H}
theorem marksCorrect (old : ∀ j, ∀ x ∈ S j, (p x).site 36=w.site 36 ↔ (g j).live=true)
    (sub : ∀ j, (x j).1 ∈ S j) (runs : ∀ j, Models8 (p (x j).1) w (r j))
    (e : exactRows (fun j => completePath (p (x j).1) (x j).2) (completePath w b) R l) :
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
      exact (e.free i).1 n hn
    refine ⟨⟨(runs _).1,fit,?_⟩,?_,?_,?_⟩
    · rintro z q
      rw [←Option.some.inj q]
      exact ⟨dark,by unfold stamped letter; simp only;omega⟩
    · intro z q
      rw [←Option.some.inj q]
      obtain ⟨h1,h2,h3⟩ := halfSmall (e.active i) (List.get_mem _ i.2)
      exact ⟨i.1,_,h1,_,h2.1,h3,rfl⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨sub _,mem_univ _⟩,stampHit e i⟩
    intro h
    exact (allFree (lastMark (e.active i) (List.get_mem _ i.2)) i.1.isLt h).elim
  have u : o j=none := Function.extend_apply' _ _ _ z
  rw [u]
  exact ⟨⟨(runs j).1,fit,fun _ q => nomatch q⟩,(fun _ q => nomatch q),
    mem_product.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,mem_univ _⟩,fun _ => rfl⟩
theorem wholePick (old : ∀ j, ∀ x ∈ S j, (p x).site 36=w.site 36 ↔ (g j).live=true) (plain : ∀ j,g j=.pending ∨ g j=.centered)
    (sub : ∀ j, (x j).1 ∈ S j)
    (e : exactRows (fun j => completePath (p (x j).1) (x j).2) (completePath w b) R l)
    (q : Guard (fun j => realize ((p (x j).1).site 44) (x j).2) (realize (w.site 44) b)) :
    ∃ t : Whole H, valid w R g t ∧ x ∈ t.winning p w S b := by
  choose run runs using fun j => classify8 (p (x j).1) w
  obtain ⟨s,u,h,f⟩ := fourGuard q
  let t : Whole H := ⟨run,labels (indexed l e.keys) (stamped w l),s⟩
  have z := marksCorrect old sub runs e
  have effects (j) (v : j ∈ s) := endEffect (runs j) (f j v)
  have good : t.fits g := ⟨fun j => (z j).1,fun j v =>
    ⟨(z j).2.2.2 (f j v),(effects j v).1⟩⟩
  refine ⟨t,⟨fun j => (z j).2.1,good,u,?_,l,indexed l e.keys,e.layout.1,
    paidLayout runs e,rfl,e.bound⟩,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩⟩
  · intro j
    exact statusAge (good.1 j) (plain j)
  intro j
  rw [Whole.space]
  split
  · rename_i v
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨sub j,runs j⟩,(effects j v).2⟩,mem_univ _⟩
  exact (z j).2.2.1
#print axioms wholePick
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
