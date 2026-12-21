import Uniform2754OrderedPatchedRetire
import Uniform2754OrderedLaneProduct
import Uniform2754OrderedNearRows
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


open Partial.Ordered
open _root_.Uniform2754.OrderedAssign.Placement

theorem pinMark (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (pre : Paired.Forest.Prefix (j+1) (routeOf k z) (Event.path k x))
    (hi : j+1+(g.get i).1 ≤ 44)
    (a : Ticket) (ha : a ∈ tickets (pinSets j z A g f) (f i)) :
    markAt (Event.path k a) (Event.path k x) j (g.get i).1 (g.get i).2 := by
  simp only [Continuing.tickets,takeTicket] at ha
  have u := (mem_filter.mp (show (draw k a).1 ∈ pinSets j z A g f (f i) from ha)).2 i rfl
  refine ⟨u.1,u.2.1,?_⟩
  have w := u.2.2
  change (Partial.frame (routeOf k z) j).atSite (g.get i).1
    ((routeOf k (draw k a).1).site (j+1+(g.get i).1)) (1024+(g.get i).2) at w
  unfold Partial.frame Sibling at w
  rw [drawSite k a _ hi,pre.1 j (by omega),pre.2 j (by omega)] at w
  exact w

theorem ownerRate (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (packet : LivePacket k A (routeOf k z) j M st date inner)
    (pre : Paired.Forest.Prefix (j+1) (routeOf k z) (Event.path k x))
    (hi : j+1 ≤ 32) (short : (g.get i).1 ≤ 8)
    (hg : g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3))
    (lag : ℕ) (slot : Fin 4) (pin : Pin) (U : Finset Ticket)
    (sub : U ⊆ tickets (pinSets j z A g f) (f i))
    (hits : ∀ a ∈ U, firstVisit (Event.path k a) (Event.path k x) j lag g i slot pin) :
    (U.card:ℚ) ≤ ((tickets (pinSets j z A g f) (f i)).card:ℚ) *
      laneWeights lag g.length i.val (g.get i).1 slot := by
  have stage := packet.stage (f i)
  have op := openPin (z:=z) f i stage.closed (stage.ceiling.trans (Nat.le_add_right _ _)) (by omega)
  refine laneBound (min_le_left _ _) (List.mem_toFinset.mp hg) i short hi lag slot pin
    ?_ (fun a ha => pinMark f i pre (by omega) a (sub ha)) hits
  exact fun V sv eq => sparsity op V (sv.trans sub) eq

#print axioms ownerRate
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
