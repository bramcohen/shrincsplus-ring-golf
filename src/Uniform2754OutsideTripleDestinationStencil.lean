import Uniform2754OutsideTripleDestinationDominate
import Uniform2754OutsideTripleDestinationHistory
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def stencil (x y : Site) := (regions x ∪ regions y) \ {x,y}

theorem stencilSize (x y : Site) : (stencil x y).card ≤ 12 := by
  refine (card_le_card (sdiff_subset (t:={x,y}))).trans ?_
  simpa only [regionSize] using card_union_le (regions x) (regions y)

theorem activeSite {x y s : Site} (h : Touches s x ∨ Touches s y) :
    s=x ∨ s=y ∨ s ∈ stencil x y := by
  by_cases a : s=x
  · exact Or.inl a
  by_cases b : s=y
  · exact Or.inr (Or.inl b)
  refine Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_union.mpr ?_,by simp [a,b]⟩))
  exact h.imp (fun u => loc a (touchSupport u)) (fun u => loc b (touchSupport u))

theorem quietExists (x y : Site) : ∃ s, ¬(Touches s x ∨ Touches s y) := by
  by_contra! e
  have sub : (univ : Finset Site) ⊆ insert x (insert y (stencil x y)) := by
    intro s _
    simpa only [mem_insert] using activeSite (e s)
  have h := card_le_card sub
  rw [card_univ,show Fintype.card Site = 2049 by simp [Site]] at h
  have := card_insert_le x (insert y (stencil x y))
  have := card_insert_le y (stencil x y)
  have := stencilSize x y
  omega

def quietSite (x y : Site) := Classical.choose (quietExists x y)

def jointLaw (x y : Site) (a r : ℚ) (s : Site) :=
  (if s=x then a else 0) + (if s ∈ stencil x y then r else 0) +
    (if s=quietSite x y then 1-a-(stencil x y).card*r else 0)

theorem jointLawSum (x y : Site) (a r : ℚ) : ∑ s,jointLaw x y a r s = 1 := by
  unfold jointLaw
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

variable {X : Type} {p : X → Path} {S : Finset X} {x y : Site} {M a r : ℚ}

structure JointQuote (p : X → Path) (S : Finset X) (x y : Site) (M a r : ℚ) : Prop where
  mass : (S.card:ℚ) ≤ M
  center : (countSite p S x : ℚ) ≤ M*a
  avoid : ∀ z ∈ S, (p z).site 44 ≠ y
  side : ∀ s ∈ stencil x y, (countSite p S s : ℚ) ≤ M*r
  ha : 0 ≤ a
  hr : 0 ≤ r
  valid : a+12*r ≤ 1

def jointDist (p : X → Path) (S : Finset X) (x y : Site) (M : ℚ) (s : Site) :=
  countSite p S s / M + (if s=quietSite x y then 1-S.card/M else 0)

theorem JointQuote.pad (h : JointQuote p S x y M a r) (hm : 0 < M) :
    (∀ s, 0 ≤ jointDist p S x y M s) ∧
    (∀ s, 0 ≤ jointLaw x y a r s) ∧
    (∑ s,jointDist p S x y M s) = ∑ s,jointLaw x y a r s ∧
    (∀ s, Touches s x ∨ Touches s y → jointDist p S x y M s ≤ jointLaw x y a r s) ∧
    ∀ s, (countSite p S s : ℚ) ≤ M * jointDist p S x y M s := by
  have spare : 0 ≤ 1 - S.card/M := sub_nonneg.mpr (div_le_one_of_le₀ h.mass hm.le)
  have rem (s : Site) : 0 ≤ (if s=quietSite x y then 1-S.card/M else 0) := ite_nonneg spare le_rfl
  have cap : ((stencil x y).card:ℚ)*r ≤ 12*r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast stencilSize x y) h.hr
  refine ⟨fun s => add_nonneg (div_nonneg (Nat.cast_nonneg _) hm.le) (rem s),?_,?_,?_,?_⟩
  · intro s
    have := h.ha
    have := h.hr
    have := h.valid
    unfold jointLaw; split_ifs <;> linarith
  · rw [jointLawSum]
    unfold jointDist countSite
    rw [sum_add_distrib,←sum_div,←Nat.cast_sum,←card_eq_sum_card_fiberwise
      (f:=fun z => (p z).site 44) (fun _ _ => mem_univ _),sum_ite_eq',if_pos (mem_univ _)]
    ring
  · intro s hs
    have ne : s ≠ quietSite x y := fun k => (Classical.choose_spec (quietExists x y)) (by rw [k] at hs; exact hs)
    rw [jointDist,jointLaw,if_neg ne,if_neg ne,add_zero,add_zero]
    rcases activeSite hs with e|e|e
    · rw [e,if_pos rfl]
      exact le_add_of_le_of_nonneg ((div_le_iff₀ hm).mpr (by rw [mul_comm]; exact h.center))
        (ite_nonneg h.hr le_rfl)
    · have z : countSite p S s = 0 := by
        rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
        intro i hi
        exact h.avoid i (mem_filter.mp hi).1 ((mem_filter.mp hi).2.trans e)
      rw [z,Nat.cast_zero,zero_div]
      exact add_nonneg (ite_nonneg h.ha le_rfl) (ite_nonneg h.hr le_rfl)
    · rw [if_pos e]
      exact le_add_of_nonneg_of_le (ite_nonneg h.ha le_rfl)
        ((div_le_iff₀ hm).mpr (by rw [mul_comm];exact h.side s e))
  intro s
  rw [jointDist,mul_add,mul_div_cancel₀ _ hm.ne']
  exact le_add_of_nonneg_right (mul_nonneg hm.le (rem s))

#print axioms JointQuote.pad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
