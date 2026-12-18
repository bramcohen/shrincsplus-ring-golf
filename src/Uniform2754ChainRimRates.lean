import Uniform2754ChainRimRelease
import Uniform2754ChainRimLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated Bands

variable {g : H → Status} {u : ℕ} {j : H}


def poolBase (d : Fin 4) : ℕ := if d.val ≤ 1 then 4 else 5
def recent (w : ℕ) : Status → ℕ
 | .released a _ r m => if w ≤ a then if r=2 ∧ m=true then 4 else 2 else 1
 | _ => 1

theorem commonPoint (hu : Width u) (h : Well 7 g) {p : H → Run}
    (hr : p ∈ Wide.available u 7 g) (mem : j ∈ Assignment.common (Choice.plain ∘ p) b)
    (d : Fin 4) {l i k : ℕ} (lo : 28+d.val ≤ i) (hi : i < 36) (height : k ≤ 8) :
    startCost u l i k (g j) ≤ (recent (poolBase d) (g j) : ℚ)/2048 := by
  have active : (g j).live ≠ true := by
    intro t
    have dark := (mem_filter.mp mem).2.1
    exact Cohorts.activeLive hr (mem_filter.mpr ⟨mem_univ _,t⟩) (Choice.plain.inj dark)
  have start := startAge (b:=l) hu (show 28 ≤ i by omega) hi height (g j)
  cases e : g j with
  | pending => rw [e] at start; exact start
  | centered => exact (active (by rw [e];rfl)).elim
  | released a t r m =>
    have dom := h.ready j
    rw [e] at dom start
    have ht : t < 4 := dom.2.1
    have valid (mtrue : m=true) : r≠4 := by
      subst m
      have := h.plain j a t r e
      omega
    rw [recent]
    split
    · refine start.trans ((releaseBound dom.2.2.1 valid).trans ?_)
      split <;> norm_num
    refine start.trans ((normalBound dom.2.2.1 ?_).trans ?_)
    · unfold poolBase at *
      split_ifs at * <;> omega
    norm_num

def oldUnits (s : Status) := match s with
  | .pending => (1:ℕ)
  | .released a _ _ _ => if a ≤ 5 then 1 else 8
  | .centered => 8

theorem idle (h : Well 7 g) (mem : j ∈ Assignment.common r b)
    (off : ¬ BatchData.active g r b j) :
    basicWeight (status g r b j) 1 true ≤ (oldUnits (g j) : ℚ)/2048 := by
  have quiet : (status g r b j).live ≠ true := off
  rw [commonStatus g mem] at quiet ⊢
  cases e : g j with
  | pending => norm_num [basicWeight,Flex.assigned,Status.live,density,endUnits,oldUnits]
  | centered => exact (quiet (by rw [e];rfl)).elim
  | released a t x m =>
    have dom := h.ready j
    rw [e] at dom
    have ht : t < 4 := dom.2.1
    rw [idleWeight,oldUnits]
    split_ifs <;> norm_num <;> omega

#print axioms commonPoint
#print axioms idle
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
