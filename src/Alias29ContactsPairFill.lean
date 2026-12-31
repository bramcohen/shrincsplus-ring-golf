import Alias29ContactsPairTail
import Alias29ContactsFill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
noncomputable section

variable {X : Type} {u : ℕ} {p : X → Path} {id : X → Fin u} {w : Path}
  {S : Finset X} {M : ℚ} {g : Status}
theorem validGuard (g : Status) : (g.live.toNat:ℚ) + 6*g.guardRate ≤ 1 := by
  cases g with
  | pending | centered => norm_num [Status.live,Status.guardRate]
  | released a i wide mark =>
    cases mark <;> simp only [Status.live,Status.guardRate,guard] <;>
      split_ifs <;> norm_num

theorem terminalLaw (hu : Width u) (hw : (w.site 0).val < u)
    (old : History p id w S 11 M g) :
    Bounds (w.site 44) (distribution p S M (w.site 44)) g.live.toNat g.guardRate ∧
    ∀ r, (countSite p S r:ℚ) ≤ M*distribution p S M (w.site 44) r := by
  have m := totalHistory hu hw old
  have nz := (Nat.cast_nonneg S.card).trans m
  have f : (S.card:ℚ)/M ≤ 1 := div_le_one_of_le₀ m nz
  have pos (r : Site) : 0 ≤ (if r=w.site 44+1 then 1-S.card/M else 0) := by
    split <;> linarith
  have c (r : Site) : (countSite p S r:ℚ) ≤ S.card := by
    exact_mod_cast card_filter_le S (fun x => (p x).site 44=r)
  have e : w.site 44 ≠ w.site 44+1 := by
    intro q
    have : (0:Site)=1 := add_left_cancel ((add_zero _).trans q)
    contradiction
  refine ⟨⟨fun r => add_nonneg (by positivity) (pos _),?_,?_,?_,validGuard _⟩,?_⟩
  · unfold distribution countSite
    rw [sum_add_distrib,←sum_div,←Nat.cast_sum,←card_eq_sum_card_fiberwise
      (f:=fun x => (p x).site 44) (fun _ _ => mem_univ _),sum_ite_eq',if_pos (mem_univ _)]
    ring
  · rw [distribution,if_neg e,add_zero]
    by_cases h : g.live=true
    · rw [h,Bool.toNat_true,Nat.cast_one]
      exact div_le_one_of_le₀ ((c _).trans m) nz
    have z : countSite p S (w.site 44)=0 := by
      rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact h ((old.1 x a).mp b)
    rw [z,Nat.cast_zero,zero_div];positivity
  · intro r h
    have z := regionEnd (w.site 44)
    have ne : r ≠ w.site 44+1 := by intro eq;subst r;exact z.2 h
    have nr : r ≠ w.site 44 := by intro eq;subst r;exact z.1 h
    rw [distribution,if_neg ne,add_zero]
    by_cases a : M=0
    · rw [a,div_zero];exact g.guardPos
    apply (div_le_iff₀ (lt_of_le_of_ne nz (Ne.symm a))).mpr
    rw [mul_comm]
    exact endCount hu hw old (filter_subset (fun x => (p x).site 44=r) S) r nr false (nearby h)
      (fun _ hx => (mem_filter.mp hx).2)
  · intro r
    rw [distribution,mul_add]
    by_cases a : M=0
    · rw [a,zero_mul,zero_mul,add_zero];exact (c r).trans (m.trans a.le)
    rw [mul_div_cancel₀ _ a]
    exact le_add_of_nonneg_right (mul_nonneg nz (pos _))
#print axioms terminalLaw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
-- probe orig032 1231
