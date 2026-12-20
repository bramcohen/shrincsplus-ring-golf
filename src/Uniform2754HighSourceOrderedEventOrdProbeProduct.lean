import Uniform2754HighSourceOrderedEventOrdProbeUnion
import Uniform2754HighSourceOrderedEventOrdProbeScale
import Uniform2754HighSourceOrderedEventOrdProbeSingle
import Uniform2754HighSourceOrderedEventOrdMultiFold

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (p : Phase) (S : Res) (z : ℚ)

theorem fold_scale (xs : List Helper) (F : Payout) (b : ℚ) :
    refFold k a p xs (fun l => F l * b) = refFold k a p xs F * b := by
  induction xs generalizing F with
  | nil => rfl
  | cons i xs ih =>
    rw [refFold,refFold]
    rw [←ref_scale]
    congr 1
    funext o
    exact ih (fun l => F (o :: l))

/-- With the target and patterns fixed, the probe for the union of
resolved days and the uncapped companion count factors by helper. -/
theorem probe_product (xs : List Helper) :
    refFold k a p xs (jointProbe S z) =
      (xs.map (fun i => probeValue k a i.pattern p S z 4 i.companion)).prod := by
  induction xs with
  | nil => exact joint_nil S z
  | cons i xs ih =>
    have he : (fun o => refFold k a p xs (fun l => jointProbe S z (o :: l))) =
        fun o => probe S z o * refFold k a p xs (jointProbe S z) := by
      funext o
      simp_rw [joint_cons]
      rw [mul_comm,←fold_scale]
      congr 1
      funext l
      exact mul_comm _ _
    rw [refFold,he,ref_scale,ref_probe,ih,List.map_cons,List.prod_cons]

#print axioms probe_product
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
