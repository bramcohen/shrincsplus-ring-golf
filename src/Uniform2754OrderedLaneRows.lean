import Uniform2754OrderedFixedSplit
import Uniform2754OrderedKeptShapes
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

open _root_.Uniform2754.OrderedAssign
open _root_.Uniform2754.OrderedAssign.Placement (Places Box base volume rows)
variable {g : List Tile} {lag : ℕ}

def selectedCost (j B : ℕ) (z : Core k) (s : Ranks (Fin n))
    (A : Fin n → Finset (Core k)) (P : Occurrence) (g : List Tile)
    (f : Fin g.length ↪ Fin n) (y : Fin g.length → Core k) :=
  ∑ x ∈ (Fintype.piFinset (pinSets j z A g f)).filter (fun x => x ∘ f = y),
    fixedCell j B z s P x

def ticketPrice {a : Placement.Plan g.length}
    (u : Box (routeOf k) (routeOf k z) j lag g a) (y : Fin g.length → Core k) :=
  if y ∈ Fintype.piFinset u.U then u.weight else 0

theorem ticket_sum {a : Placement.Plan g.length}
    (u : Box (routeOf k) (routeOf k z) j lag g a) :
    ∑ y, ticketPrice u y = volume u := by
  unfold ticketPrice Placement.volume
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]

theorem selected_sum (f : Fin g.length ↪ Fin n) (P : Occurrence) :
    (∑ y, selectedCost j B z s A P g f y) =
      fixedSum j B z s (pinSets j z A g f) P :=
  sum_fiberwise_of_maps_to (g:=fun x : Fin n → Core k => x ∘ f) (fun _ _ => mem_univ _) _

structure LaneRow (k : Fin 3) (z : Core k) (j lag : ℕ) (g : List Tile) where
  center : ℕ
  A : ℕ
  B : ℕ
  C : ℕ
  D : ℕ
  prefixCost : ℕ → ℚ
  q : ℕ
  copies : ℕ
  piece : ∀ a : Placement.Plan g.length, Places q center A B C D a →
    Fin copies → Box (routeOf k) (routeOf k z) j lag g a
  budget : ∀ a c, (∑ u, base (piece a c u)) ≤
    prefixCost (assignCount A B C (Placement.count a 1) (Placement.count a 2)) /
      2048^(D-Placement.count a 3)

namespace LaneRow

def due (R : LaneRow k z j lag g) (y : Fin g.length → Core k) :=
  ∑ a, ∑ c, ∑ u, ticketPrice (R.piece a c u) y

def price (R : LaneRow k z j lag g) :=
  Placement.rows R.prefixCost R.q R.center g.length R.A R.B R.C R.D lag (fun b => (g.get b).1)

theorem pay (hj : j < 32) (short : m.val < 8)
    (hg : g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3))
    (R : LaneRow k z j lag g) : (∑ y, R.due y) ≤ R.price := by
  refine le_trans ?_ (Placement.join (List.mem_toFinset.mp hg) (by omega) (by omega)
    R.prefixCost R.q R.center R.A R.B R.C R.D R.piece R.budget)
  unfold due
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [sum_comm]
  apply sum_le_sum
  intro c _
  rw [sum_comm]
  exact sum_le_sum fun u _ => (ticket_sum _).le

theorem aggregate {ι : Type} (I : Finset ι) (R : ι → LaneRow k z j lag g)
    (hj : j < 32) (short : m.val < 8)
    (hg : g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3))
    (f : Fin g.length ↪ Fin n) (P : Occurrence)
    (dom : ∀ y, selectedCost j B z s A P g f y ≤ ∑ t ∈ I, (R t).due y) :
    fixedSum j B z s (pinSets j z A g f) P ≤ ∑ t ∈ I, (R t).price := by
  rw [←selected_sum]
  refine le_trans (sum_le_sum fun y _ => dom y) ?_
  rw [sum_comm]
  exact sum_le_sum fun t _ => pay hj short hg _
#print axioms aggregate
end LaneRow
end
end Uniform2754.PriceBridge.OrderedReserve
