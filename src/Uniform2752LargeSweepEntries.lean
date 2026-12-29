import Uniform2752LargeSweepLimits
import Uniform2752LargeSweepRank

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset
noncomputable section

/-- The entry of the two capped matrices uses exactly one of the two
limits. The prices, including the rank expansion, are held fixed. -/
theorem matrix_entry (B : Block (Fin 30)) (p e : ℕ) (hp : p ≤ e)
    (upper : Bool) (c h : Fin 30) :
    matrix (splitBlock p e B) upper c h =
      ∑ d : Fin 30, if d.val ≤ (if upper then e else p) then B.mass c h d else 0 := by
  cases upper
  · simp only [matrix,splitBlock,Bool.false_eq_true,if_false,add_zero]
    refine sum_congr rfl fun d _ => ?_
    by_cases t : d.val ≤ p
    · simp [t,t.trans hp]
    · simp [t]
  · simp only [matrix,splitBlock,if_true,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    by_cases t : d.val ≤ p <;> simp [t]

/-- The samples at (c,h,m) share a target word across the four slots.
Their mass includes the arrival factor and the average over the target. -/
structure Words (X : Type) where
  samples : Fin 30 → Fin 30 → Fin 15 → Finset X
  miss : X → Finset (Fin 4)
  mass : X → ℚ
  rate : Fin 4 → ℚ
  hm : ∀ x, 0 ≤ mass x
  hr : ∀ i, 0 ≤ rate i

variable {X : Type}

def Words.entry (w : Words X) (c h : Fin 30) (m : Fin 15) :=
  rankCost (w.samples c h m) w.mass w.miss w.rate

theorem Words.nonneg (w : Words X) (c h : Fin 30) (m : Fin 15) : 0 ≤ w.entry c h m :=
  rank_nonneg _ _ _ _ (fun x _ => w.hm x) w.hr

def Words.block (w : Words X) (k : Fin 3) (b : Fin 11) :=
  byArrivals k b w.entry w.nonneg

open scoped Classical in
theorem Words.capped (w : Words X) (k : Fin 3) (b : Fin 11) (p e : ℕ) (hp : p ≤ e)
    (upper : Bool) (c h : Fin 30) :
    matrix (splitBlock p e (w.block k b)) upper c h =
      ∑ m, if feasible b c h m ∧ c.val + m.val ≤ h.val +
        (if b.val < 9 then (if upper then e else p) + allowance k b else 29)
        then ∑ x ∈ w.samples c h m, w.mass x * ∏ i ∈ w.miss x, w.rate i else 0 := by
  rw [matrix_entry _ _ _ hp,Words.block,capped_arrivals]
  simp only [Words.entry,rank_eq]

#print axioms Words.capped
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
