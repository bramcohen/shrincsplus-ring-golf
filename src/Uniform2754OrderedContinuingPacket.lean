import Uniform2754OrderedContinuingCharge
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

theorem fixedMono (j B : ℕ) (z : Core k) (s : Ranks (Fin n)) (P : Occurrence)
    (sub : ∀ a, T a ⊆ A a) :
    fixedSum j B z s T P ≤ fixedSum j B z s A P := by
  let : Nonempty (Core k) := ⟨z⟩
  apply (div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < Fintype.card (Fin n → Core k))).mp
  unfold fixedSum
  rw [←rebidPrice,←rebidPrice]
  apply avgMono
  intro x
  unfold probability
  apply avgMono
  intro b
  refine indicMono fun h => ⟨?_,h.2⟩
  exact Fintype.mem_piFinset.mpr fun i => sub i (Fintype.mem_piFinset.mp h.1 i)

theorem packetCost (S : Schedule) (m : Fin 9) (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (packet : LivePacket k A (routeOf k z) j M st date inner) (sub : ∀ a, T a ⊆ A a)
    (hi : j+1+(g.get i).1 < 44) (edge : (g.get i).2 = size (g.get i).1)
    (small : j < 4*B) (early : (g.get i).1 ≤ 8) (x : Ticket) :
    fixedSum j B z s (pinSets j z T g f) (uncharged S j m) /
      (Fintype.card (Fin n → Core k) : ℚ) ≤
    avg (fun y : Core k => splitPrice k
      (activeTicket k (patchCore (j+1) z y) B s.2 x) ⟨j,by omega⟩ (g.get i).1 B
      (tickets (pinSets j z A g f)) (f i)) := by
  have inc (a : Fin n) : pinSets j z T g f a ⊆ pinSets j z A g f a :=
    filter_subset_filter _ (sub a)
  have stage := packet.stage (f i)
  exact (div_le_div_of_nonneg_right (fixedMono j B z s (uncharged S j m) inc)
    (by positivity)).trans (pinnedCost S m f i stage.closed
      (stage.ceiling.trans (Nat.le_add_right _ _)) hi edge small early x)
#print axioms packetCost
end
end Uniform2754.PriceBridge.OrderedReserve
