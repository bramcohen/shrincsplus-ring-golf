import Uniform2754OutsideTripleDestinationPrice
import Alias29ContactsGuardLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {X : Type}

/-- An unnormalised terminal quote for a family of partial trajectories. -/
structure Quote (p : X → Path) (S : Finset X) (x : Site) (M a r δ : ℚ) : Prop where
  mass : (S.card:ℚ) ≤ M
  center : (countSite p S x : ℚ) ≤ M*a
  side : ∀ s ∈ regions x, (countSite p S s : ℚ) ≤ M*(r + shift x δ s)
  valid : a+6*r ≤ 1

variable {p : X → Path} {S : Finset X} {x : Site} {M a r δ : ℚ}

theorem Quote.centered (mass : (S.card:ℚ) ≤ M)
    (loc : ∀ y ∈ S, (p y).site 44=x) : Quote p S x M 1 0 0 := by
  refine ⟨mass,?_,?_,by norm_num⟩
  · simpa [countSite,filter_true_of_mem loc] using mass
  intro s h
  have ne : x≠s := by rintro rfl; exact (regionEnd _).1 h
  have e : countSite p S s=0 := by
    rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
    intro y hy
    exact ne ((loc y (mem_filter.mp hy).1).symm.trans (mem_filter.mp hy).2)
  simp [e,shift]

theorem Quote.pad (h : Quote p S x M a r δ) (hm : 0 < M) :
    Cap x (distribution p S M x) a r δ ∧
      ∀ s, (countSite p S s : ℚ) ≤ M * distribution p S M x s := by
  have spare : 0 ≤ 1 - S.card/M := sub_nonneg.mpr (div_le_one_of_le₀ h.mass hm.le)
  have rem (s : Site) : 0 ≤ (if s=x+1 then 1-S.card/M else 0) := ite_nonneg spare le_rfl
  refine ⟨⟨fun s => add_nonneg (div_nonneg (Nat.cast_nonneg _) hm.le) (rem s),?_,?_,?_,h.valid⟩,?_⟩
  · unfold distribution countSite
    rw [sum_add_distrib,←sum_div,←Nat.cast_sum,←card_eq_sum_card_fiberwise
      (f:=fun y => (p y).site 44) (fun _ _ => mem_univ _),sum_ite_eq',if_pos (mem_univ _)]
    ring
  · have e : x ≠ x+1 := by
      intro k
      exact (by decide : (0:Site) ≠ 1) (add_left_cancel ((add_zero _).trans k))
    rw [distribution,if_neg e,add_zero,div_le_iff₀ hm,mul_comm]
    exact h.center
  · intro s m
    have e : s ≠ x+1 := by rintro rfl; exact (regionEnd _).2 m
    rw [distribution,if_neg e,add_zero,div_le_iff₀ hm,mul_comm]
    exact h.side s m
  intro s
  rw [distribution,mul_add,mul_div_cancel₀ _ hm.ne']
  exact le_add_of_nonneg_right (mul_nonneg hm.le (rem s))

/-- Full terminal transfer. The target column is averaged once and every helper
has an independent fresh column after its trajectory has been selected. -/
theorem transfer {H : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
    (p : X → Path) (S : H → Finset X) (x : Site) (M a r δ : H → ℚ)
    (h : ∀ j, Quote p (S j) x (M j) (a j) (r j) (δ j)) :
    (∑ y ∈ Fintype.piFinset S, momentAt x (sitesOf p y) 1) ≤
      (∏ j,M j) * singlePrice x a r := by
  have nn (j) := (Nat.cast_nonneg _).trans (h j).mass
  by_cases pos : ∀ j, 0 < M j
  · let W := fun j => distribution p (S j) (M j) x
    have q := price x W a r δ (fun j => ((h j).pad (pos j)).1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q (prod_nonneg fun j _ => nn j))
    rw [countProjection p S (fun e => momentAt x e 1),momentEq,mul_sum]
    apply sum_le_sum
    intro e _
    rw [←mul_assoc,←prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      (fun j _ => ((h j).pad (pos j)).2 (e j))) (momentPositive ..)
  push Not at pos
  obtain ⟨j,e⟩ := pos
  have z := le_antisymm e (nn j)
  have emp : S j = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (by exact_mod_cast ((h j).mass.trans e)))
  have no : Fintype.piFinset S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    have k := Fintype.mem_piFinset.mp hy j
    rw [emp] at k
    exact notMem_empty _ k
  rw [no,sum_empty,prod_eq_zero (mem_univ j) z,zero_mul]

#print axioms transfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
