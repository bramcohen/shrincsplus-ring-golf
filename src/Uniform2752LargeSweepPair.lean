import Uniform2752LargeSweepOrdinary

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

open _root_.Short2755.Primary.RootGame.Alias29.Contacts

theorem unique_finish {X : Type} (S : Finset X) (d : X → Leg) (s : ℕ)
    (start : ∀ x, (d x).start = s)
    (inj : Function.Injective (fun x => (d x).finish)) : uniqueLag S d := by
  intro x _ y _ hx hy eq
  have a := (d x).support hx
  have b := (d y).support hy
  apply inj
  change (d x).finish = (d y).finish
  unfold Leg.lag at eq
  have := start x
  have := start y
  omega

def priorRate (A : ℕ → ℚ) (s n : ℕ) := if n ≤ s then A (s-n) else 0

theorem physical_pair (p : Path) (s dst : ℕ) (roots : Finset ℕ) (guard : Bool)
    (target : if guard then distant p s dst else normalTarget p s dst)
    (A : ℕ → ℚ) (pos : ∀ t, 0 ≤ A t) :
    (∑ t ∈ roots, A t * (legD p t s dst).delta) +
      (∑ t ∈ roots, A t * (legO p t s dst).delta) ≤
      (if guard then 10*priorRate A s 9 + 4*priorRate A s 10 + priorRate A s 11
        else 4*priorRate A s 10 + priorRate A s 11) / 2048 := by
  let d := fun t => legD p t s dst
  let o := fun t => legO p t s dst
  have hd : uniqueLag roots d := unique_finish roots d s (fun _ => rfl) (fun _ _ h => h)
  have ho : uniqueLag roots o := unique_finish roots o s (fun _ => rfl)
    (fun _ _ h => Nat.succ.inj h)
  have lowD (t) (_ : t ∈ roots) (h : (d t).delta ≠ 0) :
      (if guard then 9 else 10) ≤ (d t).lag := by
    cases guard
    · exact normal_min p t 0 (d t) (placed_D p t) rfl target h
    · exact guard_D_min p t s dst target h
  have lowO (t) (_ : t ∈ roots) (h : (o t).delta ≠ 0) :
      (if guard then 8 else 9) ≤ (o t).lag := by
    cases guard
    · have q := normal_min p t 1 (o t) (placed_O p t) rfl target h
      change 10 ≤ s-t at q
      change 9 ≤ s-(t+1)
      omega
    · exact guard_O_min p t s dst target h
  apply le_trans _ (weighted_pair roots roots d o guard (priorRate A s)
    (fun _ => by unfold priorRate; split; exact pos _; exact le_rfl) hd ho lowD lowO)
  refine le_of_eq (congrArg₂ (· + ·) (sum_congr rfl fun t _ => ?_)
    (sum_congr rfl fun t _ => ?_))
  · by_cases h : (d t).delta = 0
    · simp only [d] at h ⊢
      rw [h,mul_zero,mul_zero]
    have lt : t < s := ((d t).support h).1
    rw [priorRate,if_pos (show (d t).lag ≤ s from Nat.sub_le _ _),show s-(d t).lag = t by change s-(s-t)=t; omega]
  · by_cases h : (o t).delta = 0
    · simp only [o] at h ⊢
      rw [h,mul_zero,mul_zero]
    have lt : t+1 < s := ((o t).support h).1
    rw [priorRate,if_pos (show (o t).lag+1 ≤ s by change s-(t+1)+1 ≤ s; omega),show s-((o t).lag+1) = t by change s-(s-(t+1)+1)=t; omega]

#print axioms physical_pair
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
