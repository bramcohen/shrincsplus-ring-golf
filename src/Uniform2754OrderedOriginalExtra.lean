import Uniform2754OrderedPatchedChoice
import Uniform2754OrderedExtraMean
import Uniform2754OrderedContinuingRoles
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

open Paired.Forest.Single Paired.Forest.Single.Prefix
open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}
open Return.OrbitBill

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {g : List Tile} {d : ℕ}

open Continuing

variable {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {st : Fin n → Paired.Status} {date : Fin n → ℤ} {inner : Fin n}


namespace Conditional

def earlyPaths (k : Fin 3) (x : Ticket) (p : Fin 44) (d : ℕ) (j : Option (Fin n)) :
    Ticket → Path :=
  j.elim (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.carry k x p (d+1))
    (fun _ => Event.path k)

theorem originalExtra {p : Fin 44} (small : p.val < 4*B) (d : ℕ) (U : Fin n → Finset (Core k))
    (x : Ticket) :
    original B U x ≤ mean (extra univ (tickets U))
      (fun a => avg (future (4*B) (Event.path k x)
        (fun j => earlyPaths k x p d j (a j)))) := by
  unfold original
  refine extraMean ⟨x,mem_univ _⟩ _ _ _ ?_
  intro z
  refine Continuing.avgCopy (k:=k) (x:=x) small (Equiv.refl _) (fun _ => Equiv.refl _)
    (fun _ => rfl) ?_ ?_
  · exact fun i _ _ _ _ => ⟨some i,rfl⟩
  exact fun _ _ _ _ h => h
#print axioms originalExtra
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
