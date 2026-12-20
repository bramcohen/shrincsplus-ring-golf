import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
namespace Short2755.Primary.RootGame.Alias29.Saturate
open Finset
set_option maxHeartbeats 1800000
variable {H : Type} [DecidableEq H]
def weight (p : H → ℚ) (u s : Finset H) :=
  (∏ j ∈ s, p j) * (∏ j ∈ u \ s, (1-p j))
def law (p : H → ℚ) (u : Finset H) (f : ℕ → ℚ) (i : ℕ) :=
  ∑ s ∈ u.powerset, weight p u s * f (min 4 (i+s.card))
def run (f : ℕ → ℚ) : List ℚ → ℕ → ℚ
  | [],i => f (min 4 i)
  | a::l,i => (1-a)*run f l i + a*run f l (min 4 (i+1))
theorem step (p : H → ℚ) (u : Finset H) (f : ℕ → ℚ) (i : ℕ) (x : H) (hx : x ∉ u) :
    law p (insert x u) f i = (1-p x)*law p u f i + p x*law p u f (min 4 (i+1)) := by
  unfold law
  rw [sum_powerset_insert hx,mul_sum,mul_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun s hs => ?_
    have h : x ∉ s := fun e => hx ((mem_powerset.mp hs) e)
    have h' : x ∉ u \ s := fun e => hx (mem_sdiff.mp e).1
    rw [weight,weight,insert_sdiff_of_notMem _ h,prod_insert h']
    ring
  · refine sum_congr rfl fun s hs => ?_
    have h : x ∉ s := fun e => hx ((mem_powerset.mp hs) e)
    rw [weight,weight,insert_sdiff_insert,sdiff_insert_of_notMem hx,prod_insert h,card_insert_of_notMem h,
      show min 4 (i+(s.card+1)) = min 4 (min 4 (i+1)+s.card) by omega]
    ring
theorem viaList (p : H → ℚ) (l : List H) (hl : l.Nodup) (f : ℕ → ℚ) (i : ℕ) :
    law p l.toFinset f i = run f (l.map p) i := by
  induction l generalizing i with
  | nil => simp [law,weight,run]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,step _ _ _ _ _ (by simpa),List.map_cons,run,ih hl,ih hl]
theorem atZero [Fintype H] (p : H → ℚ) (f : ℕ → ℚ) :
    (∑ s ∈ (univ : Finset H).powerset, ((∏ j ∈ s, p j) * (∏ j ∈ univ \ s, (1-p j))) *
      f (min 4 s.card)) = run f (univ.toList.map p) 0 := by
  simpa only [toList_toFinset,law,weight,zero_add] using viaList p univ.toList (nodup_toList _) f 0
#print axioms atZero
end Short2755.Primary.RootGame.Alias29.Saturate
