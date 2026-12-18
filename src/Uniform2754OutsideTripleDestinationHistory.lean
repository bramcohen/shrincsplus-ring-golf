import Uniform2754OutsideTripleDestinationRelease
import Uniform2754OutsideTripleDestinationMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def middle : Stage → Prop
  | .released a _ _ _ => a=8
  | _ => False

def displacement (w : Path) (t : ℕ) (wide : Bool) : ℤ :=
  (if wide then 2 else 1) * (1-2*(w.dir t).toNat)

def skew (w : Path) : Stage → ℚ
  | .released a i wide _ => tilt (44-(4*a+i+1)) (displacement w (4*a+i) wide)
  | _ => 0

def alpha (g : Stage) : ℚ := if g.live then 1 else 0
def beta (g : Stage) : ℚ := if g.live then 0 else if middle g then 4/2048 else 1/2048

variable {X : Type} {u : ℕ} {p : X → Path} {key : X → Fin u} {w : Path}
  {S : Finset X} {M : ℚ} {g : Stage}

/-- Terminal tariff for the pre-existing ordinary History interface. The
wide release case does not need to spend its additional credit here. -/
theorem historyQuote (hu : Width u) (hw : (w.site 0).val < u)
    (h : History p key w S 11 M g) :
    Quote p S (w.site 44) M (alpha g) (beta g) (skew w g) := by
  have mass := totalHistory hu hw h
  cases g with
  | centered =>
    exact Quote.centered mass (fun y hy => (h.1 y hy).mpr rfl)
  | pending =>
    have bp : beta .pending = 1/2048 := by
      rw [beta,if_neg (by decide),if_neg (show ¬ middle .pending from id)]
    rw [bp]
    change Quote p S (w.site 44) M 0 (1/2048) 0
    refine ⟨mass,?_,?_,by norm_num⟩
    · have empty : countSite p S (w.site 44) = 0 := by
        rw [countSite,card_eq_zero,eq_empty_iff_forall_notMem]
        intro y hy
        exact Bool.false_ne_true ((h.1 y (mem_filter.mp hy).1).mp (mem_filter.mp hy).2)
      simp [empty]
    intro s hs
    have ne : s ≠ w.site 44 := by rintro rfl;exact (regionEnd _).1 hs
    have b := chargedTail hu hw h (filter_subset (fun y => (p y).site 44=s) S)
      s ne (nearby hs) (fun _ hy => (mem_filter.mp hy).2)
    simpa only [countSite,Stage.guardRate,shift,ite_self,add_zero,sub_zero] using b
  | released a i wide mark =>
    have less := h.2.2.1
    have fin := h.2.2.2.1
    let t := 4*a+i
    have ht : t+1 ≤ 44 := by dsimp [t];omega
    have htier : beta (.released a i wide mark) = tariff (44-(t+1)) := by
      have equiv : 8 ≤ 44-(t+1) ∧ 44-(t+1)<12 ↔ a=8 := by dsimp [t];omega
      rw [beta,if_neg (by change ¬ false=true; decide),tariff]
      by_cases e : a=8
      · rw [if_pos (show middle (.released a i wide mark) from e),if_pos (equiv.mpr e)]
      rw [if_neg (show ¬middle (.released a i wide mark) from e),if_neg (mt equiv.mp e)]
    rw [htier]
    have c : 1 ≤ (credit wide mark:ℚ) := by exact_mod_cast charged wide mark
    have old := sparseMono p h.2.1 (Subset.refl S)
      (div_le_self ((Nat.cast_nonneg _).trans mass) c)
    have bounds : -2 ≤ displacement w t wide ∧ displacement w t wide ≤ 2 := by
      unfold displacement
      cases wide <;> cases w.dir t <;> decide
    exact Quote.released ht bounds.1 bounds.2 old (h.2.2.2.2)
      (fun y hy e => Bool.false_ne_true ((h.1 y hy).mp e))

variable {H : Type} [Fintype H] [DecidableEq H]
def central (g : H → Stage) := univ.filter fun i => (g i).live
def premium (g : H → Stage) := univ.filter fun i => middle (g i)

theorem historyTransfer [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (S : H → Finset X) (M : H → ℚ) (g : H → Stage)
    (h : ∀ i, History p key w (S i) 11 (M i) (g i)) (J : ℕ)
    (num : (premium g).card ≤ J) :
    (∑ y ∈ Fintype.piFinset S, momentAt (w.site 44) (sitesOf p y) 1) ≤
      (∏ j,M j) * guard (Fintype.card H) (central g).card J := by
  refine aggregate p S (w.site 44) M (fun i => skew w (g i)) (central g) (premium g) J ?_ num ?_
  · intro i hi
    have e := (mem_filter.mp hi).2
    simp only [central,mem_sdiff,mem_univ,mem_filter,true_and]
    cases b : g i <;> simp [b,middle,Stage.live] at e ⊢
  intro i
  simpa only [live,offPrice,central,premium,mem_filter,mem_univ,true_and,alpha,beta] using
    historyQuote hu hw (h i)

#print axioms historyTransfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
