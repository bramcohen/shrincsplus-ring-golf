import Uniform2754OrdinaryHistoryProbePickInner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

def averaged (w : Path) (d : Fin 4) (f : Paired.Mask) (a : H → Path) :=
  mean2 (fun y z => Wide.History2754.Witness.verifiedSuffix d (futurePath w y z false false) f a)
def averagedFee (w : Path) (d : Fin 4) : Cut.Fee H :=
  fun i a => ∑ m ∈ Partial.missing d,avg
    (realWord w 7 (Partial.due i d m) m (averaged w d m) a)

theorem throughMask (w : Path) (d : Fin 4) (i : Bool) (a : H → Path) :
    mean2 (fun y z => Wide.History2754.Witness.maskedFee d (futurePath w y z false false) i a) =
      averagedFee w d i a := by
  unfold Wide.History2754.Witness.maskedFee averagedFee
  rw [meanSum]
  apply sum_congr rfl
  intro m _
  exact aheadWord w 7 le_rfl (Partial.due i d m) a m (fun y z =>
    Wide.History2754.Witness.verifiedSuffix d (futurePath w y z false false) m)

theorem throughPrice (w : Path) (d : Fin 4) (n : ℕ) (i : Bool) (a : H → Path) :
    mean2 (fun y z => Cut.priceTo (futurePath w y z false false) 7
      (Wide.History2754.Witness.maskedFee d (futurePath w y z false false)) n i a) =
      Cut.priceTo w 7 (averagedFee w d) n i a := by
  induction n generalizing i a with
  | zero => exact throughMask w d i a
  | succ n ih =>
    simp only [Cut.priceTo]
    rw [meanSum]
    apply sum_congr rfl
    intro m _
    rw [aheadWord w _ (Nat.sub_le _ _) _ a m
      (fun y z => Cut.priceTo (futurePath w y z false false) 7
        (Wide.History2754.Witness.maskedFee d (futurePath w y z false false)) n (pending m))]
    simp only [ih]

#print axioms throughPrice
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
