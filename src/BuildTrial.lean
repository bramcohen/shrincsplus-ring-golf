import KeyActual
import SmallFinish
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
namespace Build
open RootInactive (heavy)
variable {I J : Type} [Fintype I] [Fintype J] {q : ℕ}
    {μ : Law I} (x : J → I → ℚ) (z : ℚ) (other : I → ℚ)

def ceilingAt (i : I) := max Alt131.c (sumAt (litAt x) i) + paidAt x z other i

omit [Fintype I] in
theorem base (hz : 0 ≤ z) (ho : ∀ i, 0 ≤ other i) (i : I) :
    floorQ ≤ ceilingAt x z other i := by
  have h : 0 ≤ ∑ j, heavy (x j i) :=
    sum_nonneg fun _ _ => sub_nonneg.mpr (min_le_left _ _)
  have e : 0 ≤ paidAt x z other i := by
    unfold paidAt
    have := ho i
    positivity
  exact le_trans (show floorQ ≤ Alt131.c by decide +kernel)
    ((le_max_left _ _).trans (le_add_of_nonneg_right e))

def tape (μ : Law I) (hz : 0 ≤ z) (ho : ∀ i, 0 ≤ other i) : Tape I where
  toLaw := μ
  mx i := min 1 (ceilingAt x z other i)
  low i := le_min (by decide +kernel) (base x z other hz ho i)
  hi _ := min_le_left _ _

structure Costs (μ : Law I) where
  weak : I → ℚ
  dead : I → ℚ
  early : I → ℚ
  weakMean : μ.ev weak ≤ 3*Alt131.c/2^24
  deadMean : μ.ev dead ≤ 1/2^160

variable (hz : 0 ≤ z) (ho : ∀ i, 0 ≤ other i) (c : FactorialCount μ q) (d : Costs μ)
def trial : Trial I q where
  tape := tape x z other μ hz ho
  light := sumAt (litAt x)
  extra := paidAt x z other
  weak := d.weak
  dead := d.dead
  weakMean := d.weakMean
  deadMean := d.deadMean
  count := c.terminal
  earlyScore := d.early

def difference (x : J → I → ℚ) (early : I → ℚ) (i : I) :=
  (early i)^2 * scale^2 - (sumAt x i)^2

theorem comparison (i : I) :
    (d.early i)^2 * scale^2 ≤ (sumAt x i)^2 + difference x d.early i := by
  unfold difference; exact le_of_eq (by ring)
#print axioms base
#print axioms trial
#print axioms comparison
end Build
end
end Short2755.Primary.RootGame.CellChoice
