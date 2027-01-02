import Alias29ContactsPairTail
import Alias29ContactsFill
import Alias29ContactsGuardLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
section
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

open scoped Classical
def forcedEnd (w : Path) (r : Site) : Option Bool → Prop
  | none => True
  | some o => r = pairSite (w.site 44) (w.dir 43) o

def endRate (g : Status) : Option Bool → ℚ
  | none => 1
  | some _ => g.pairRate

def endMass (w : Path) (π : Site → ℚ) (r : Site) : Option Bool → ℚ
  | none => π r
  | some o => if r = pairSite (w.site 44) (w.dir 43) o then 1 else 0

variable {X H : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
  {u : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}

theorem endSiteOff (w : Path) (o : Bool) :
    pairSite (w.site 44) (w.dir 43) o ≠ w.site 44 := by
  intro h
  have u := congrArg Fin.val h
  have := (w.site 44).isLt
  cases o <;> cases c : w.dir 43 <;> simp [pairSite,c] at u <;> omega

theorem endUpper {S : Finset X} {g : Status} {M : ℚ} (hu : Width u)
    (hw : (w.site 0).val < u) (old : History p key w S 11 M g)
    (r : Site) (o : Option Bool) (h : forcedEnd w r o) :
    (countSite p S r:ℚ) ≤ M * endRate g o * endMass w (distribution p S M (w.site 44)) r o := by
  cases o with
  | none => simpa only [endRate,mul_one,endMass] using (terminalLaw hu hw old).2 r
  | some o =>
    change r = pairSite _ _ _ at h
    subst r
    rw [endMass,if_pos rfl,mul_one,endRate]
    refine endCount hu hw old (filter_subset (fun x => (p x).site 44=pairSite (w.site 44) (w.dir 43) o) S) _ (endSiteOff w o) true ?_ ?_
    · rw [if_pos rfl]
      exact fun x hx => Or.inr ⟨43,o,rfl,(mem_filter.mp hx).2⟩
    exact fun x hx => (mem_filter.mp hx).2

variable (p : X → Path) {S : H → Finset X} {g : H → Status} {M : H → ℚ}

def endTotal (w : Path) (π : H → Site → ℚ) (l : H → Option Bool) :=
  ∑ e : H → Site, (∏ j, endMass w (π j) (e j) (l j)) * momentAt (w.site 44) e 1

theorem endBound (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, History p key w (S j) 11 (M j) (g j))
    (l : H → Option Bool) :
    (∑ a ∈ Fintype.piFinset S, if ∀ j, forcedEnd w (sitesOf p a j) (l j)
        then momentAt (w.site 44) (sitesOf p a) 1 else 0) ≤
      (∏ j, M j) * (∏ j, endRate (g j) (l j)) *
        endTotal w (fun j => distribution p (S j) (M j) (w.site 44)) l := by
  let B (e : H → Site) := if ∀ j, forcedEnd w (e j) (l j) then momentAt (w.site 44) e 1 else 0
  rw [countProjection p S B,endTotal,mul_sum]
  apply sum_le_sum
  intro e _
  rw [←mul_assoc,←prod_mul_distrib,←prod_mul_distrib]
  have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (old j))
  have v (j) : 0≤endRate (g j) (l j) := by cases l j;exact zero_le_one;exact Status.pairPos _
  have q (j) : 0≤endMass w (distribution p (S j) (M j) (w.site 44)) (e j) (l j) := by
    cases l j
    · exact (terminalLaw hu hw (old j)).1.1 _
    rw [endMass];split <;> norm_num
  unfold B
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      (fun j _ => endUpper hu hw (old j) (e j) (l j) (h j))) (momentPositive ..)
  rw [mul_zero]
  exact mul_nonneg (prod_nonneg fun j _ => mul_nonneg (mul_nonneg (nz j) (v j)) (q j)) (momentPositive ..)

#print axioms endBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
