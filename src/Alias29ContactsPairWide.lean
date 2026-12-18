import Alias29ContactsPairUnit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10500
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ} {g : H → Status}
def off (b : ℕ) (g : H → Status) := univ \ atAge b g 0
structure Wide (b : ℕ) (g : H → Status) where
  A : Finset H
  B : Finset H
  small : B ⊆ A
  sub : A ⊆ off b g
  large : marked b g 2 ∪ marked b g 3 ⊆ A
  top : highest b g 2 ∪ highest b g 3 ⊆ B
  n : A.card = min 4 (off b g).card
  m : B.card = min 2 (off b g).card

theorem wideExist (h : Restrict b g) : Nonempty (Wide b g) := by
  have l (a : ℕ) (ha : a=2 ∨ a=3) : marked b g a ⊆ off b g := by
    intro j v
    have z := (mem_filter.mp (mem_filter.mp v).1).2
    exact mem_sdiff.mpr ⟨mem_univ _,fun r => by have := (mem_filter.mp r).2;omega⟩
  have m (a : ℕ) : highest b g a ⊆ marked b g a := by
    intro j v
    obtain ⟨y,z⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨y,by omega⟩
  have k (a : ℕ) (l : a<4) : (highest b g a).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj i hi
    obtain ⟨p,y⟩ := mem_filter.mp hj
    obtain ⟨q,u⟩ := mem_filter.mp hi
    have := (mem_filter.mp p).2
    have := (mem_filter.mp q).2
    exact h.2 _ _ (by omega) (by omega) (by omega) (by omega)
  have c := union_subset (l 2 (by decide)) (l 3 (by decide))
  have f : (marked b g 2 ∪ marked b g 3).card ≤ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add (smallMarks h 2 (by decide)) (smallMarks h 3 (by decide)))
  obtain ⟨A,x,y,z⟩ := exists_subsuperset_card_eq c (le_min f (card_le_card c)) (min_le_right _ _)
  have d := (union_subset_union (m 2) (m 3)).trans x
  have t : (highest b g 2 ∪ highest b g 3).card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (k 2 (by decide)) (k 3 (by decide)))
  obtain ⟨B,v,w,r⟩ := exists_subsuperset_card_eq d (le_min t (card_le_card (d.trans y))) (by omega)
  exact ⟨⟨A,B,w,y,x,v,z,r⟩⟩

namespace Wide
variable (p : Wide b g)
def rate (j : H) := if j∈p.B then 4 else if j∈p.A then 2 else if j∈off b g then 1 else 0

theorem entry (h : Restrict b g) (hu : Width u) (hb : b<11) (j : H) (d : Bool) :
    sideRate (g j) u b (some d)*2048 ≤ p.rate j := by
  have l := h.1 j
  obtain ⟨v,z⟩ := legalAge l
  let a := ageAt b (g j)
  have R : j ∈ atAge b g a := mem_filter.mpr ⟨mem_univ _,rfl⟩
  by_cases y : a=0
  · have f := v.mp y
    simp [sideRate,f]
  have m : j∈off b g := mem_sdiff.mpr ⟨mem_univ _,fun r => y (mem_filter.mp r).2⟩
  have r : 1 ≤ p.rate j := by unfold rate;split_ifs <;> omega
  have c : a=2 ∨ a=3 → badge (g j) ≤ p.rate j := by
    intro t
    have e : badge (g j)≠1 → j∈p.A := by
      intro e
      have e' : j∈marked b g a := mem_filter.mpr ⟨R,e⟩
      apply p.large; apply mem_union.mpr; rcases t with t|t <;> rw [t] at e' <;> simp [e']
    have f : badge (g j)=4 → j∈p.B := by
      intro f
      have f' : j∈highest b g a := mem_filter.mpr ⟨R,f⟩
      apply p.top; apply mem_union.mpr; rcases t with t|t <;> rw [t] at f' <;> simp [f']
    unfold rate;split_ifs <;> grind
  have s := tariffRate hu hb l (if d then 2 else 0)
  rw [sideRate,if_neg (mt v.mpr y)]
  apply le_trans (mul_le_mul_of_nonneg_right s (by norm_num))
  rw [tariff,if_neg y]
  split
  · have e := smallStart hu hb
    have f : (1:ℚ) ≤ p.rate j := by exact_mod_cast r
    linarith
  have x : enter (ageAt b (g j)) (if d then 2 else 0) (badge (g j)) ≤ 2*p.rate j := by
    change enter a _ _ ≤ _
    unfold enter;split_ifs <;> omega
  have x' := (Nat.cast_le (α:=ℚ)).mpr x
  norm_num at x'
  linarith
end Wide
#print axioms Wide.entry
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
