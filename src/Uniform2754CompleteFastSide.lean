import Uniform2754CompleteRunMenu
import Uniform2754CompleteMomentField
import Alias29ContactsPairRankProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

open _root_.Alias29.CDF (Quad)

def fastTerm (b : ℕ) (t : Quad) (r : Run) : ℕ :=
  let a := r.atom 1
  (if Paired.readily b t a.visit then Paired.spanCount b t a.lo a.hi else 0) * runNum r

def fastSide (b : ℕ) (t : Quad) (c s : Bool) :=
  ((runMenu c s).map (fastTerm b t)).sum

theorem fastSide_eq (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j) :
    fastSide j.val (ceilingDigits j D y) = sideNum j D y := by
  funext c s
  rw [sideNum,←menu_eq,List.sum_toFinset _ (menuNodup c s),fastSide]
  congr 2
  funext r
  rw [Paired.oneFast _ _ (ceiling_le j D y)]
  rfl

def fastRates (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j) :=
  fastSide j.val (ceilingDigits j D y)

theorem packedList (j : Fin 11) (D : Finset (Fin 4)) (u v R : ℕ) :
    packedMoment j D u v R =
      ((List.finRange (Paths.radix j.val)).map (fun y => pairAt (fastRates j D y) u v R)).sum := by
  simp only [fastRates,fastSide_eq,packedMoment,RankDraw]
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]

#print axioms packedList

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
