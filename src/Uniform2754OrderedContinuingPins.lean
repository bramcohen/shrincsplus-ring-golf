import Uniform2754OrderedFixedSplit
import Uniform2754OrderedContinuingTickets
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

theorem closedPin (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (ha : Closed (routeOf k) (A (f i)) d) (lo : d ≤ j+1+(g.get i).1) :
    Closed (routeOf k) (pinSets j z A g f (f i)) (j+1+(g.get i).1) := by
  intro a ha' y pre
  obtain ⟨old,mark⟩ := mem_filter.mp ha'
  refine mem_filter.mpr ⟨ha a old y ⟨fun t e => pre.1 t (e.trans lo),
    fun t e => pre.2 t (e.trans_le lo)⟩,?_⟩
  intro u eu
  have eq := f.injective eu
  subst u
  have h := mark i rfl
  unfold pinnedRole markAt FrameOf.marker unitTape at h ⊢
  simp only [pre.1 _ le_rfl] at h
  exact h

theorem openPin (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (ha : Closed (routeOf k) (A (f i)) d) (lo : d ≤ j+1+(g.get i).1)
    (hi : j+1+(g.get i).1 ≤ 44) :
    Exposed k (j+1+(g.get i).1) (onCore k (pinSets j z A g f (f i))) :=
  visibleCore (closedPin f i ha lo) le_rfl hi
theorem startPin (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (pre : Paired.Forest.Prefix (j+1) (routeOf k z) (Event.path k x))
    (hi : j+1+(g.get i).1 ≤ 44) (edge : (g.get i).2 = size (g.get i).1)
    (y : Ticket) (hy : y ∈ Continuing.tickets (pinSets j z A g f) (f i)) :
    (firstFrame k x j).atSite (g.get i).1 ((Event.path k y).site (j+1+(g.get i).1))
      (1024+size (g.get i).1) := by
  simp only [Continuing.tickets,takeTicket] at hy
  have a := (mem_filter.mp (show (draw k y).1 ∈ pinSets j z A g f (f i) from hy)).2 i rfl
  have w := a.2.2
  change (Partial.frame (routeOf k z) j).atSite (g.get i).1
    ((routeOf k (draw k y).1).site (j+1+(g.get i).1)) (1024+(g.get i).2) at w
  unfold Partial.frame Sibling at w
  rw [drawSite k y _ hi,edge,pre.1 j (by omega),pre.2 j (by omega)] at w
  exact w
#print axioms openPin
#print axioms startPin
end
end Uniform2754.PriceBridge.OrderedReserve
