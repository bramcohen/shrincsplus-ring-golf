import Uniform2754OrderedContinuingEvent
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

open Reentry.Paired.Forest

theorem freeRanks (B : ℕ) (r q : Ranks (Fin n)) (w : Path) (a : Fin n → Path)
    (b : PhysicalRanks.Column) (c : Fin n → PhysicalRanks.Column)
    (u : checkFrom (4*B) w a (Paired.Forest.clamp B q r) b c) :
    checkFrom (4*B) w a r b c := by
  refine ⟨fun t lo hi => ?_,u.2⟩
  have h := u.1 t lo hi
  simpa only [Paired.covered,Direct,GoodSend,stripDigits,Paths.ordinary,Paired.Forest.clamp,
    if_neg (show ¬ t/4 < B by omega)] using h

theorem observe (B : ℕ) (P : Occurrence)
    (req : ∀ a x, P k n a x → Event.regular k a x)
    (z : Core k) (a : Fin n → Core k) (q r : Ranks (Fin n)) :
    Cut.observedAt k n P z a (Paired.Forest.clamp B q r) ≤
      future (4*B) (routeOf k z) (routeOf k ∘ a) r := by
  let f := fun e : Cut.Extras k n =>
    Masks.ind (checkFrom (4*B) (routeOf k z) (routeOf k ∘ a) r e.2.1 e.1.2)
  refine le_trans (b:=avg f) (avgMono fun e => indicMono fun h =>
    freeRanks B r q _ _ _ _ (cutCheck k n _ P req z a _ e h)) ?_
  unfold f future
  rw [avgProd (A:=(Fin n → Event.Other k) × (Fin n → PhysicalRanks.Column)),avgProd (A:=Fin n → Event.Other k)]
  simp only [avgProd (A:=PhysicalRanks.Column),avgConst]
  exact le_rfl

theorem fixed (j B : ℕ) (P : Occurrence)
    (req : ∀ a x, P k n a x → Event.regular k a x)
    (z : Core k) (a : Fin n → Core k) (q : Ranks (Fin n)) :
    fixedCell j B z q P a ≤ avg (fun y : Core k =>
      avg (future (4*B) (routeOf k (patchCore (j+1) z y)) (routeOf k ∘ a))) := by
  rw [fixedCell,enterEq,show Masks.ind (priorDuty z B false a) = 1 by
    simp [Masks.ind,priorDuty],one_mul,swapAvg]
  exact avgMono fun y => avgMono fun r => observe B P req _ a q r
#print axioms fixed
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
