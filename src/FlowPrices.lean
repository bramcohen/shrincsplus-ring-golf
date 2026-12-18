import PulseFinish
import FlowResult
namespace Short2755.Primary.Trio.Track
open Windows Credit Coverage Finset TrioCross Block.Flow
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

abbrev Tables := Fin 31 → Bool → Block.Flow.Table
variable (i : Fin 31) (c : Tables)

def rounded (seven : Bool) := quotePrice (c i seven) (load i)
def validRow := ∀ b, Block.Flow.Fits (c i b) (load i) b
  (Block.pulseKernel (load i) b) (Both.curve i)
def validSiblings := ∀ b, Block.Flow.Fits (c i b) (load i) b
  (Sibling.pulseKernel (load i) b) (Sibling.lastCurve i)

theorem roundedOrdinary (h : validRow i c) (b : Bool) : Both.pulseRaw i b ≤ rounded i c b :=
  certified _ _ _ _ _ (h b)
theorem roundedSibling (h : validSiblings i c) (b : Bool) : Sibling.twinRaw i b ≤ rounded i c b :=
  certified _ _ _ _ _ (h b)

def roundedAllowance := Sibling.combined i (rounded i c) (Sibling.borderFee i)

theorem mixOrder (f g : Bool → ℚ) (border : Trio.Phys → ℚ) (h : ∀ b, f b ≤ g b) :
    Sibling.combined i f border ≤ Sibling.combined i g border := by
  have a := max_le_max (le_refl (0:ℚ)) (h true)
  have b := max_le_max a (h false)
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg _ _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add a le_rfl) (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add b le_rfl) (by norm_num))

theorem roundedSiblingBound (h : validSiblings i c) :
    Sibling.twinAllowance i ≤ roundedAllowance i c :=
  mixOrder i _ _ _ (roundedSibling i c h)

#print axioms roundedOrdinary
#print axioms roundedSiblingBound
end
end Short2755.Primary.Trio.Track
