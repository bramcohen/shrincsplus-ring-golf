import Alias29ContactsTail
import Alias29ContactsEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset PhysicalRanks
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
noncomputable section

theorem nearby {x r : Site} (h : r ∈ regions x) :
    Support ((r.val:ℤ)-x.val) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  simp only [shifts,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨512,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num
  · refine ⟨-512,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num
  · refine ⟨513,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num
  · refine ⟨-513,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num
  · refine ⟨1024,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num
  · refine ⟨-1024,by decide,?_⟩;unfold Geometry.same;rw [Fin.val_add];norm_num

variable {X : Type} {u : ℕ} {p : X → Path} {id : X → Fin u} {w : Path}
  {S : Finset X} {M : ℚ} {g : Stage}

def countSite (p : X → Path) (S : Finset X) (r : Site) :=
  (S.filter (fun x => (p x).site 44=r)).card

def distribution (p : X → Path) (S : Finset X) (M : ℚ) (center r : Site) :=
  countSite p S r / M + if r=center+1 then 1-S.card/M else 0

theorem validGuard (g : Stage) : (g.live.toNat:ℚ) + 6*g.guardRate ≤ 1 := by
  cases g with
  | pending | centered => norm_num [Stage.live,Stage.guardRate]
  | released a i wide mark =>
    cases mark <;> simp only [Stage.live,Stage.guardRate,terminalRate] <;>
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
    exact chargedTail hu hw old (filter_subset (fun x => (p x).site 44=r) S) r nr (nearby h)
      (fun _ hx => (mem_filter.mp hx).2)
  · intro r
    rw [distribution,mul_add]
    by_cases a : M=0
    · rw [a,zero_mul,zero_mul,add_zero];exact (c r).trans (m.trans a.le)
    rw [mul_div_cancel₀ _ a]
    exact le_add_of_nonneg_right (mul_nonneg nz (pos _))
#print axioms terminalLaw
end
end Short2755.Primary.RootGame.Alias29.Reentry
-- probe orig032 1231
