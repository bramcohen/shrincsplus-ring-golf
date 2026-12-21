import Uniform2754OrderedPartialRank
import Uniform2754OrderedContinuingCell
import Uniform2754OrderedContinuingSplice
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

namespace PartialWord
open Reentry.Paired.Forest
variable {I : Type} [Fintype I] [DecidableEq I] {P : I → Path} {Q : Option I → Path} {p : Fin 44}
variable {B : ℕ}

theorem observe (s B : ℕ) (P : Occurrence)
    (req : ∀ a x, P k n a x → Event.regular k a x)
    (z : Core k) (a : Fin n → Core k) (q r : Ranks (Fin n)) :
    Cut.observedAt k n P z a (Paired.Forest.clamp B q r) ≤
      required s B (routeOf k z) (routeOf k ∘ a) q r := by
  let f := fun e : Cut.Extras k n =>
    Masks.ind (checkFrom s (routeOf k z) (routeOf k ∘ a) (Paired.Forest.clamp B q r) e.2.1 e.1.2)
  refine le_trans (b:=avg f) (avgMono fun e => indicMono fun h =>
    cutCheck k n s P req z a _ e h) ?_
  unfold f required future
  rw [avgProd (A:=(Fin n → Event.Other k) × (Fin n → PhysicalRanks.Column)),avgProd (A:=Fin n → Event.Other k)]
  simp only [avgProd (A:=PhysicalRanks.Column),avgConst]
  exact le_rfl

theorem fixed (j B : ℕ) (P : Occurrence)
    (req : ∀ a x, P k n a x → Event.regular k a x)
    (z : Core k) (a : Fin n → Core k) (q : Ranks (Fin n)) :
    fixedCell j B z q P a ≤ avg (fun y : Core k =>
      avg (required (j+1) B (routeOf k (patchCore (j+1) z y)) (routeOf k ∘ a) q)) := by
  rw [fixedCell,enterEq,show Masks.ind (priorDuty z B false a) = 1 by
    simp [Masks.ind,priorDuty],one_mul,swapAvg]
  exact avgMono fun y => avgMono fun r => observe (j+1) B P req _ a q r
#print axioms fixed

end PartialWord
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
