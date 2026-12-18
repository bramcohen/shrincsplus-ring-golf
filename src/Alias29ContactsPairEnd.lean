import Alias29ContactsPairFill
import Alias29ContactsGuardLaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500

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
