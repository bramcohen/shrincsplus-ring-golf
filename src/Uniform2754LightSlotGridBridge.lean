import Uniform2754LightSlotGrid
import Uniform2754LightArrivalExpansion

/-! UNTESTED. Expand each counted group into its individual slots.
The q16 packed profile then agrees with the original late-stride digits
through total count eight. -/
namespace Uniform2754.LightSlotGrid
open Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate.ArrivalExpansion
open Short2755.Primary.RootGame.Alias29.Reentry.Paired (Window)
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse (incomingWord incomingWord_expansion)
open Alias29.Radix
set_option maxHeartbeats 1600000

def rates : List SlotGroup → Rates
  | [] => []
  | g :: gs => List.replicate g.count (g.early,g.late) ++ rates gs

private theorem table_congr (a b q : ℕ) (xs : Rates) (gs : List SlotGroup)
    (h : ∀ n ≤ q, ∀ e ≤ n, table xs n e = entry q gs n e)
    (n e : ℕ) (hn : n ≤ q) (he : e ≤ n) :
    table ((a,b) :: xs) n e = advance a b (entry q gs) n e := by
  simp only [table, nextTable, advance, h n hn e he]
  have early : table xs (n-1) (e-1) = entry q gs (n-1) (e-1) :=
    h (n-1) (by omega) (e-1) (by omega)
  rw [early]
  by_cases hl : e < n
  · rw [h (n-1) (by omega) e (by omega)]
  · simp only [if_neg hl]

theorem table_entry (q : ℕ) (gs : List SlotGroup) :
    slotCount gs ≤ q → ∀ n ≤ q, ∀ e ≤ n, table (rates gs) n e = entry q gs n e := by
  induction gs with
  | nil =>
    intro _ n hn e he
    simp only [rates, table, entry, expansion]
    rw [Nat.succ_mul]
    by_cases z : n = 0
    · simp [z, show e = 0 by omega]
    · rw [if_neg (by omega), if_neg (by omega)]
  | cons g gs tail =>
    obtain ⟨m,a,b⟩ := g
    induction m with
    | zero =>
      intro hc n hn e he
      simp only [rates, List.replicate_zero, List.nil_append, entry, expansion_zero_head]
      exact tail (by simpa [slotCount] using hc) n hn e he
    | succ m ih =>
      intro hc n hn e he
      simp only [slotCount] at hc
      have prev := ih (by simp only [slotCount]; omega)
      rw [entry_succ q a b m gs n e (by omega) he hn]
      have r : rates (⟨m+1,a,b⟩ :: gs) = (a,b) :: rates (⟨m,a,b⟩ :: gs) := by
        simp only [rates, List.replicate_succ, List.cons_append]
      rw [r]
      exact table_congr a b q _ _ prev n e hn he

theorem grid_incoming (u b : ℕ) (w : Window)
    (hc : slotCount (groups w u b 16) ≤ 16) (n e : ℕ) (hn : n < 9) (he : e ≤ n) :
    lanes (rates (groups w u b 16)) (9*n+e) =
      incomingWord u b 16 w (e+17*(n-e)) := by
  rw [lanes, show (9*n+e)%9 = e by omega, show (9*n+e)/9 = n by omega,
    if_pos (by omega), table_entry 16 _ hc n (by omega) e he, entry, incomingWord_expansion]

#print axioms table_entry
#print axioms grid_incoming
end Uniform2754.LightSlotGrid
