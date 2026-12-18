import Uniform2754ChainWarmProofTraceSent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
namespace RoundedRates
namespace Send
open PhysicalSum.ChainRim.Temperature (joint)

open Wide.History2754.Draws (blockLimit)

/-- Only the total and late activations, two output indices and four remaining
    counts are needed after the second offset expansion. -/
structure Ticket where
  count : ℕ
  follow : ℕ
  arrivals : ℕ
  late : ℕ
  recent : ℕ
  special : ℕ
  older : ℕ
  flagged : ℕ
  deriving DecidableEq

def receipt (q : ℕ) (d : Fin 4) (r : Marked) (j n t h c z : ℕ) : Ticket :=
  let C := q-(r.base.lit+n)
  let a := r.base.one-t
  let y := min (C-a) (oldBound d (r.base.two-c) r.base.three)
  ⟨r.base.lit,j,n,t,a,r.one-h,y,min y (oldBound d (r.two-z) r.three)⟩

def Ticket.cell (e : Ticket) (q : ℕ) (d : Fin 4) (v : ℕ) : PhysicalSum.ChainRim.PackedRow.Cell :=
  let C := q-(e.count+e.arrivals)
  let R := e.count-e.follow
  let N := e.follow+e.arrivals
  ⟨⟨q,C,R,q-v,q-v-C+e.recent,v,2,five C e.recent e.special e.older e.flagged⟩,
   if N≤5 then N else min q (blockLimit N),e.count*(2^(d.val+1)-2),
   fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2)⟩

def Ticket.price (e : Ticket) (W : Library) (q : ℕ) (d : Fin 4) (m v : Mask) (i : ℕ) :=
  max 0 (PhysicalSum.ChainRim.Temperature.menuCost W q d e.count m v (e.cell q d i))

theorem invoice (q : ℕ) (d : Fin 4) (W : Library) (m v : Mask) (r : Marked) (j n t h c z i : ℕ) :
    max 0 (PhysicalSum.ChainRim.Temperature.joint W q d r m j 0 0 0 0 0 0 v i n t h c z) =
      (receipt q d r j n t h c z).price W q d m v i := by rfl

def settle (k q : ℕ) (d : Fin 4) (W : Library) (D : EndCharges)
    (m v : Mask) (r : Marked) (j n t h c z : ℕ) :=
  if n < k then ∑ i ∈ range (j+n+1),
    D v j n t i * (receipt q d r j n t h c z).price W q d m v i
  else 0

theorem settleExact (u k q : ℕ) (d : Fin 4) (W : Library) (D : EndCharges)
    (m : Mask) (j : ℕ) (r : Marked) :
    lastCharge u k q d W D m j r =
      ∑ v : Mask,Offset.planned (r.step j 0 0 0 0)
        (q-(r.step j 0 0 0 0).base.size) (current u 8) (settle k q d W D m v r j) := by
  rfl

#print axioms invoice
#print axioms settleExact
