import Alias29ContactsPairSnapshot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
  {g : H → Status} {w : Window}

def highest (b : ℕ) (g : H → Status) (a : ℕ) :=
  (atAge b g a).filter fun j => badge (g j) = 4

structure Paint (b : ℕ) (g : H → Status) (a t : ℕ) (S : Finset H) where
  main : Finset H
  top : Finset H
  sub : main ⊆ S
  small : top ⊆ main
  cost : marked b g a ⊆ main
  more : highest b g a ⊆ top
  n : main.card = min t S.card
  k : top.card = if t=2 then 1 else 0

theorem paint (h : Restrict b g) (a t : ℕ) (s : Finset H) (l : a<4)
    (x : marked b g a ⊆ s) (v : within s.card t) (m : coveredBy b g a t) :
    Nonempty (Paint b g a t s) := by
  have d := v.2.1
  have n : (marked b g a).card ≤ t := by
    interval_cases t
    · apply le_of_eq;apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨e,f⟩ := mem_filter.mp hj
      have z := m j (mem_filter.mp e).2
      have c := (legalAge (h.1 j)).2
      change badge (g j) ≤ 1 at z
      omega
    · apply card_le_one.mpr
      intro j hj k hk
      have y (u) (hu : u ∈ marked b g a) : ageAt b (g u)=a ∧ badge (g u)=2 := by
        obtain ⟨e,f⟩ := mem_filter.mp hu
        have z := (mem_filter.mp e).2
        have r := m u z
        change badge (g u)≤2 at r
        have c := (legalAge (h.1 u)).2
        exact ⟨z,by omega⟩
      obtain ⟨p,q⟩ := y _ hj
      obtain ⟨i,u⟩ := y _ hk
      exact h.2 _ _ (by omega) (by omega) (by omega) (by omega)
    exact smallMarks h a l
  obtain ⟨B,mb,bs,cb⟩ := exists_subsuperset_card_eq x
    (le_min n (card_le_card x)) (min_le_right _ _)
  have sub : highest b g a ⊆ B := by
    intro j hj
    obtain ⟨p,y⟩ := mem_filter.mp hj
    exact mb (mem_filter.mpr ⟨p,by omega⟩)
  have z : (highest b g a).card ≤ if t=2 then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro j hj k hk
      obtain ⟨p,y⟩ := mem_filter.mp hj
      obtain ⟨q,u⟩ := mem_filter.mp hk
      have := (mem_filter.mp p).2
      have := (mem_filter.mp q).2
      exact h.2 _ _ (by omega) (by omega) (by omega) (by omega)
    apply le_of_eq;apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨p,y⟩ := mem_filter.mp hj
    have c := m j (mem_filter.mp p).2
    unfold budget at c
    split_ifs at c <;> omega
  obtain ⟨T,ht,tb,ct⟩ := exists_subsuperset_card_eq sub z (by
    have := v.2.2;split <;> omega)
  exact ⟨⟨B,T,bs,tb,mb,ht,cb,ct⟩⟩
#print axioms paint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
