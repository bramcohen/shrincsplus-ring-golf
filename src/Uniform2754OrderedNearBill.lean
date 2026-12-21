import Uniform2754OrderedContinuingPacket
import Uniform2754OrderedLastTile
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


def nearBill (p : Fin 44) (B : ℕ) (z : Core k) (s : Ranks (Fin n))
    (A : Fin n → Finset (Core k)) (x : Ticket) (g : List Tile)
    (f : Fin g.length ↪ Fin n) : ℚ :=
  if h : 0 < g.length then
    let i : Fin g.length := ⟨g.length-1,by omega⟩
    avg (fun y : Core k => splitPrice k
      (activeTicket k (patchCore (p.val+1) z y) B s.2 x) p (g.get i).1 B
      (tickets (pinSets p.val z A g f)) (f i))
  else 0

theorem nearPaid (hj : j < 32) (short : m.val < 8) (small : j < 4*B)
    (packet : LivePacket k A (routeOf k z) j M st date inner) (sub : ∀ a, T a ⊆ A a)
    (hg : g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3))
    (f : Fin g.length ↪ Fin n) (x : Ticket) :
    fixedSum j B z s (pinSets j z T g f) (uncharged S j m) /
      (Fintype.card (Fin n → Core k) : ℚ) ≤ nearBill ⟨j,by omega⟩ B z s A x g f := by
  have route := List.mem_toFinset.mp hg
  obtain ⟨len,fit⟩ := Cover.route_bounds (min_le_left _ _) route
  have pos : 0 < g.length := by omega
  let i : Fin g.length := ⟨g.length-1,by omega⟩
  have edge := (Cover.rightTile (min_le_left _ _) route i).mpr (by unfold i;dsimp;omega)
  have bnd := (fit _ (List.get_mem g i)).1
  rw [nearBill,dif_pos pos]
  exact packetCost S m f i packet sub (by omega) edge small (by omega) x
#print axioms nearPaid
end
end Uniform2754.PriceBridge.OrderedReserve
