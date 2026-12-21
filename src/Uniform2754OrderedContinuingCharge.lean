import Uniform2754OrderedContinuingSplit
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


theorem pinnedCost (S : Schedule) (m : Fin 9) (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (ha : Closed (routeOf k) (A (f i)) d) (lo : d ≤ j+1+(g.get i).1)
    (hi : j+1+(g.get i).1 < 44) (edge : (g.get i).2 = size (g.get i).1)
    (small : j < 4*B) (early : (g.get i).1 ≤ 8) (x : Ticket) :
    fixedSum j B z s (pinSets j z A g f) (uncharged S j m) /
      (Fintype.card (Fin n → Core k) : ℚ) ≤
    avg (fun y : Core k => splitPrice k
      (activeTicket k (patchCore (j+1) z y) B s.2 x) ⟨j,by omega⟩ (g.get i).1 B
      (tickets (pinSets j z A g f)) (f i)) := by
  have req : ∀ (a : Bucket n) u, uncharged S j m k n a u → Event.regular k a u :=
    fun _ _ e => e.1.1.1.1
  refine (Continuing.cost j B _ req z _ s x).trans (avgMono fun y => ?_)
  exact splitPin f i ha lo (activePrefix j (by omega) y B s.2 x) hi edge small early
#print axioms pinnedCost
end
end Uniform2754.PriceBridge.OrderedReserve
