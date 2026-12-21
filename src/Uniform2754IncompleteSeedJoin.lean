import Uniform2754IncompleteSeedMasks
import Uniform2754IncompleteSeedFactor
import Uniform2754IncompleteSeedWays
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

theorem joined_transform {m n : ℕ} (hm : m < 16) (hn : n < 16) (i h : ℕ) :
    (h.factorial : ℚ) *
      conv (failedSlots m).length (conv (failedSlots n).length (tailCost i)) h =
    ∑ v : Masks.Mask × Masks.Mask, if selects m v.1 ∧ selects n v.2 then
      terminalPrice8 (degree4 v.1 + degree4 v.2) i h else 0 := by
  rw [←conv_add,←joined_count m n hm hn,←Equiv.sum_comp pairMask8]
  change (h.factorial : ℚ) * (∑ j ∈ range (h+1),
    (ways (joined m n).card j : ℚ) * tailCost i (h-j)) = _
  rw [←end_convolution,←transform_end]
  have e : (joined m n).powerset = univ.filter (fun A => A ⊆ joined m n) := by
    ext A
    simp
  rw [e,sum_filter]
  apply sum_congr rfl
  intro A _
  change _ = if selects m (left8 A) ∧ selects n (right8 A) then
    terminalPrice8 (degree4 (left8 A)+degree4 (right8 A)) i h else 0
  by_cases sub : A ⊆ joined m n
  · rw [if_pos sub,if_pos ((joined_sub m n A).mp sub),card8 A]
  rw [if_neg sub,if_neg (mt (joined_sub m n A).mpr sub)]

#print axioms joined_transform
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
