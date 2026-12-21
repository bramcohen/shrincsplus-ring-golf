import Uniform2754OrderedOuterPin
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


theorem fundedPacket (S : Schedule) (m : Fin 9) (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (packet : LivePacket k A (routeOf k z) j M st date inner) (sub : ∀ a, T a ⊆ A a)
    (hi : j+1+(g.get i).1 < 44) (edge : (g.get i).2 = size (g.get i).1)
    {cert : ℕ} (valid : Wave.valid n cert) (short : 4*B ≤ j+4) (top : 4*B ≤ 36)
    (early : (g.get i).1 ≤ 8) (x : Ticket) :
    fixedSum j B z s (pinSets j z T g f) (uncharged S j m) /
      (Fintype.card (Fin n → Core k) : ℚ) ≤
    avg (fun y : Core k => fundedPrice k
      (activeTicket k (patchCore (j+1) z y) B s.2 x) ⟨j,by omega⟩ (g.get i).1 B cert s
      (tickets (pinSets j z A g f)) (f i)) := by
  have inc (a : Fin n) : pinSets j z T g f a ⊆ pinSets j z A g f a :=
    filter_subset_filter _ (sub a)
  have stage := packet.stage (f i)
  have req : ∀ (a : Bucket n) u, uncharged S j m k n a u → Event.regular k a u :=
    fun _ _ e => e.1.1.1.1
  refine (div_le_div_of_nonneg_right (fixedMono j B z s (uncharged S j m) inc)
    (by positivity)).trans ((PartialWord.cost j B _ req z _ s x).trans (avgMono fun y => ?_))
  exact fundedPin f i stage.closed (stage.ceiling.trans (Nat.le_add_right _ _))
    (activePrefix j (by omega) y B s.2 x) hi edge valid short top early
#print axioms fundedPacket
end
end Uniform2754.PriceBridge.OrderedReserve
