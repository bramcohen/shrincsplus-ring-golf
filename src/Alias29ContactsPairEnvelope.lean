import Alias29ContactsPairFinal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7600

variable {H : Type} [Fintype H] [DecidableEq H]
  (w : Path) (g : H → Status) (π : H → Site → ℚ)
  (bound : ∀ j, Bounds (w.site 44) (π j) (g j).live.toNat (g j).guardRate)

def mixed (l : H → Option Bool) (j : H) (s : Site) := endMass w (π j) s (l j)
def filled (j : H) := fill (w.site 44) (g j).live.toNat (g j).guardRate

include bound in
theorem replace (l : H → Option Bool) :
    endTotal w π l ≤ moment (w.site 44) (mixed w (filled w g) l) 1 := by
  have e : endTotal w π l = moment (w.site 44) (mixed w π l) 1 := (momentEq (w.site 44) (mixed w π l) 1).symm
  rw [e]
  apply Masks.replacement
  · intro _;norm_num [PhysicalRanks.uniform]
  · intro h i
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold mixed;cases l h
    · exact (bound h).pos _
    rw [endMass];split <;> norm_num
  · intro h i
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold mixed;cases l h
    · exact fillPositive (bound h) _
    rw [endMass];split <;> norm_num
  · intro h
    unfold draws
    rw [drawSum,drawSum]
    unfold mixed
    cases l h
    · exact (bound h).total.trans (fillSum ..).symm
    rfl
  · intro h i t hit
    have supp : Support ((i.1.val : ℤ)-(w.site 44).val) := touchSupport (affectsTouch hit)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold mixed
    cases l h
    · simp only [endMass,filled]
      by_cases eq : i.1=w.site 44
      · rw [eq,fillCenter]; exact (bound h).center
      rw [(fillFlat (w.site 44) _ _).2 _ eq supp]
      exact (bound h).other _ (loc eq supp)
    exact le_rfl

def fixedAvoid (d o : Bool) (t : Column) (m : Masks.Mask) : ℚ :=
  1 - (Masks.hitsAt realize (fun x => Masks.avoids x (realize 0 t) m)
    (pairSite 0 d o) : ℚ) / 1020

theorem moved (x : Site) (d o : Bool) : pairSite x d o = x + pairSite 0 d o := by
  apply Fin.ext
  cases d <;> cases o <;> simp [pairSite,Fin.val_add]

theorem exactAvoid (x : Site) (d o : Bool) (t : Column) (m : Masks.Mask) :
    (∑ j : Site × Column, Masks.perColumn (fun s => if s = pairSite x d o then 1 else 0) j *
      Masks.silent (realize j.1 j.2) (realize x t) m) = fixedAvoid d o t m := by
  rw [Fintype.sum_prod_type]
  simp_rw [Masks.silentEq,Masks.singleSite realize _ (fun a => Masks.avoids a (realize x t) m)]
  rw [sum_eq_single (pairSite x d o)]
  · simp only [if_true,one_mul,cardColumn,Nat.cast_ofNat,fixedAvoid]
    rw [moved]
    have e : Masks.hitsAt realize (fun a => Masks.avoids a (realize x t) m) (x+pairSite 0 d o) =
        Masks.hitsAt realize (fun a => Masks.avoids a (realize 0 t) m) (pairSite 0 d o) := by
      unfold Masks.hitsAt;congr 1
      refine filter_congr (fun i _ => not_congr ?_)
      exact avoidsAdd x (realize (pairSite 0 d o) i) t m
    rw [e]
  · intro y _ h; simp [h]
  simp

#print axioms replace
#print axioms exactAvoid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
