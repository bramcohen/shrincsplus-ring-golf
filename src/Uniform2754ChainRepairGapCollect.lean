import Uniform2754ChainRepairGapClamp
import Uniform2754ChainRepairGapIndexed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Cut
variable {H : Type} [Fintype H] [DecidableEq H]
def entered (w : Path) (b : ℕ) (T : Tail H) (c : ℕ) (r : Ranks H) (e : Bool) (a : H → Path) :=
  avg (fun s => localFee w a b c T e (clamp c r s))

theorem enteredStep {T : Tail H} (w : Path) (b : ℕ) (hb : b ≤ 11) (h : ∀ e a r,0 ≤ T e a r)
    (i : Fin 11) (hi : i.val<b) (e : Bool) (r : Ranks H) (a : H → Path) :
    entered w b T i.val r e a  ≤ 
      ∑ d : Mask, avg (ask w i.val (needMask e d) d
        (fun z t => entered w b T (i.val+1) (put i (z,t) r) (pending d)) a) := by
  rw [entered,expand i]
  refine le_trans (avgMono fun z => avgMono fun s =>
    fixedWord w b a hb h i hi e z _ (clampFixed i z r s)) ?_
  simp_rw [avgSeries,clampPut]
  refine sum_le_sum fun d _ => ?_
  rw [avgProd]
  refine avgMono fun z => ?_
  rw [ask]
  split
  · rename_i g
    simp only [if_pos g,avgTimes,entered]
    exact le_rfl
  rename_i g
  simp only [if_neg g,avg,sum_const_zero,zero_div]
  exact le_rfl

theorem enteredPos {T : Tail H} (w : Path) (b : ℕ) (h : ∀ e a r,0 ≤ T e a r)
    (c : ℕ) (r : Ranks H) (e : Bool) (a : H → Path) : 0 ≤ entered w b T c r e a :=
  div_nonneg (sum_nonneg fun _ _ => positiveAt w b a h ..) (by positivity)

#print axioms enteredStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
