import Alias29ContactsPairSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Palette
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10500
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
  {g : H → Status} {w : Window} (p : Palette b g w)

theorem hidden (j : H) (e : j ∉ atAge b g 0) (_x : j ∉ p.X) (y : j ∉ p.Y) :
    1 ≤ ageAt b (g j) ∧ ageAt b (g j) ≤ 4 ∧
    (ageAt b (g j)=2 → w.y=4 ∧ badge (g j)=1) := by
  have l : ageAt b (g j)≠0 := fun v => e (mem_filter.mpr ⟨mem_univ _,v⟩)
  refine ⟨by omega,?_,?_⟩
  · cases g j <;> simp [ageAt]
  intro h
  have a : j∈atAge b g 2 := mem_filter.mpr ⟨mem_univ _,h⟩
  have n : p.Y ≠ atAge b g 2 := fun t => y (t.symm ▸ a)
  have v : p.Y.card < (atAge b g 2).card := lt_of_not_ge (fun z => n (eq_of_subset_of_card_le p.ay z))
  have := p.cy
  have := p.h.y
  exact ⟨by omega,of_not_not fun u => y (p.my (mem_filter.mpr ⟨a,u⟩))⟩

theorem unseen (j : H) (z : j∉p.Z) (h : ageAt b (g j)=3) :
    w.z=4 ∧ badge (g j)=1 := by
  have a : j∈atAge b g 3 := mem_filter.mpr ⟨mem_univ _,h⟩
  have c := p.h.capZ.1
  exact ⟨le_antisymm c (le_of_not_gt (fun v => z (p.allZ v a))),
    of_not_not fun u => z (p.mz (mem_filter.mpr ⟨a,u⟩))⟩

/-- Common dominance rule for both entry slots and both terminal charges. -/
theorem dominate (A : ℕ → ℕ → ℚ) (s : ℚ)
    (mono : ∀ a : ℕ, a=2 ∨ a=3 → ∀ i j, 1  ≤  i → i  ≤  j → j  ≤  4 → A a i  ≤  A a j)
    (one : ∀ t, A 1 t = 0)
    (zero : ∀ t, A 0 t=0)
    (old : ∀ t, A 4 t ≤ s ∧ A 4 t ≤ A 3 1)
    (spare : 0 ≤ s)
    (young : 0 ≤ A 3 1 ∧ A 2 1  ≤  A 3 1)
    (late : w.y=4 → A 2 1  ≤  s)
    (full : w.z=4 → A 3 1  ≤  s)
    (j : H) :
    A (ageAt b (g j)) (badge (g j))  ≤ 
      p.assign 0 0 (A 2) (A 3) s j := by
  have h := p.h.reach.1 j
  have d := (legalAge h).2
  unfold assign
  split
  · rename_i z;rw [(mem_filter.mp z).2,zero]
  rename_i e
  split
  · rename_i z;rw [(mem_filter.mp (p.ax z)).2,one]
  rename_i x
  split
  · rename_i z
    have a := (mem_filter.mp (p.ay z)).2
    have := p.yellow.valid j
    rw [a]
    exact mono _ (Or.inl rfl) _ _ (by omega) (p.yellow.dominates _ h a) (by omega)
  rename_i y
  obtain ⟨l,u,a⟩ := p.hidden j e x y
  split
  · have c := p.blue.valid j
    have v := mono 3 (Or.inr rfl) 1 (p.blue.color j) (by decide) (by omega) (by omega)
    have t : ageAt b (g j)=1 ∨ ageAt b (g j)=2 ∨ ageAt b (g j)=3 ∨ ageAt b (g j)=4 := by omega
    rcases t with t|t|t|t
    · rw [t,one];exact young.1.trans v
    · rw [t,(a t).2];exact young.2.trans v
    · rw [t];exact mono _ (Or.inr rfl) _ _ (by omega) (p.blue.dominates _ h t) (by omega)
    rw [t];exact (old _).2.trans v
  rename_i z
  have t : ageAt b (g j)=1 ∨ ageAt b (g j)=2 ∨ ageAt b (g j)=3 ∨ ageAt b (g j)=4 := by omega
  rcases t with t|t|t|t
  · rw [t,one];exact spare
  · rw [t,(a t).2];exact late (a t).1
  · rw [t,(p.unseen j z t).2];exact full (p.unseen j z t).1
  rw [t];exact (old _).1
#print axioms dominate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Palette
