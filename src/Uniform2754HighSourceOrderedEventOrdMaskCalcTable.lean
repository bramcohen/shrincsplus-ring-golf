import Uniform2754HighSourceOrderedEventOrdMaskCalcDay
import Uniform2754HighSourceOrderedEventOrdMaskCalcAdd
import Uniform2754HighSourceOrderedEventOrdProbeSum
import Uniform2754HighSourceOrderedEventOrdMultiProduct

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (p : Phase) (paid : Res) (fee : Fin 4 → ℚ)
  (tail : ℕ → ℚ) (n : ℕ) (xs : List Helper)

/-- Signed expansion over the 16 masks. Clipping enters only in the
continuation applied to the exact companion count. -/
def maskTable : ℚ :=
  ∑ S : Res, (∑ j ∈ range (xs.length+1),
    counts k a p S xs j * tail (min 16 (n+j))) * multiplier p paid fee S

theorem table_eq :
    refFold k a p xs (fullPay p paid fee tail n) = maskTable k a p paid fee tail n xs := by
  let T := fun j => tail (min 16 (n+j))
  let A := fun S l => payoff S T l * multiplier p paid fee S
  have he : fullPay p paid fee tail n = fun l => ∑ S : Res, A S l :=
    funext fun l => full_expand p paid fee tail n l
  rw [he,fold_sum k a p xs A univ,maskTable]
  apply sum_congr rfl
  intro S _
  unfold A
  rw [fold_scale,mask_sum]

theorem table_ordinary :
    refFold k a none xs (groupPay paid fee tail n) =
      maskTable k a none paid fee tail n xs := by
  rw [←full_none,table_eq]

theorem table_front (d : Fin 4) :
    refFold k a (some d) xs (frontGroup paid fee tail n d) =
      maskTable k a (some d) paid fee tail n xs := by
  rw [←full_front,table_eq]

#print axioms table_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
