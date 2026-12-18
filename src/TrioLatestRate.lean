import TrioLatestCount
import TrioLatestSelect
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio.Joint (wire Wire)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace Window.Latest
variable {q : ℕ} (D : Finset (Fin q))
def gapEvent (g : Valid) (B : Fin q → Path) := ∃ j : Ticket D g.val, accepts D g.val j B

theorem gapCost (hD : D.card=4) (g : Valid) :
    umean (Fin q → Path) (fun B => if gapEvent D g B then 1 else 0) ≤ fee g.val*(2049^3/2048^12) := by
  have yes := someEvent (fun j B => accepts D g.val j B)
    ((1/(2^33 * 2^slots g.val):ℚ)^4) (ticketRate D hD g.val g.property)
  apply le_trans _ (le_trans yes ?_)
  · apply umean_mono
    intro B
    by_cases h : gapEvent D g B
    · rw [if_pos h,if_pos (show ∃ j, accepts D g.val j B from h)]
    rw [if_neg h,if_neg (show ¬∃ j, accepts D g.val j B from h)]
  rw [show Fintype.card (Ticket D g.val)=2049^3 * (size g.val.2.1.val *
       (size g.val.2.2.val*size (slack g.val))) by
    simp only [Ticket,Fintype.card_prod,rowCard D hD,Triple,Fintype.card_fin]
    rfl]
  push_cast
  have p := singleCost g.val
  field_simp
  linarith only [p]

theorem rate (hD : D.card=4) :
    umean (Fin q → Path) (fun B => if marked D B then 1 else 0) ≤ 496*2049^3/2048^12 := by
  let f (g : Valid) (B : Fin q → Path) : ℚ := if gapEvent D g B then 1 else 0
  have a (B : Fin q → Path) : (if marked D B then (1:ℚ) else 0) ≤ ∑ g, f g B := by
    have nn (g) (_ : g ∈ univ) : 0≤f g B := by unfold f; split <;> norm_num
    split
    · rename_i h
      obtain ⟨g,hg⟩ := obtainTicket D B hD h
      apply le_trans _ (single_le_sum nn (mem_univ g))
      exact (if_pos (show gapEvent D g B from hg) : f g B=1).ge
    exact sum_nonneg nn
  apply (umean_mono a).trans
  rw [umean_sum]
  apply (sum_le_sum fun g _ => gapCost D hD g).trans
  rw [←sum_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right feeTotal (by positivity)
#print axioms rate
end Window.Latest
end
end Short2755.Primary.TrioCross
