import Uniform2754OrderedConditionalMass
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

open Reentry.Partial.Ordered

def continuation (p : Fin 44) (B : ℕ) (U : Fin n → Finset (Core k))
    (i : Fin n) (e : ℕ) (x : Ticket) :=
  mean (padSet (tickets U) i) (fun a => avg (future (4*B) (Event.path k x)
    (fun j => ticketRoles k x p e i j (a j))))

def residual (p : Fin 44) (B : ℕ) (z : Core k) (s : Ranks (Fin n))
    (A : Fin n → Finset (Core k)) (x : Ticket) (g : List Tile) (f : Fin g.length ↪ Fin n) :=
  if h : 0 < g.length then
    let i : Fin g.length := ⟨g.length-1,by omega⟩
    avg (fun y : Core k => continuation p B (pinSets p.val z A g f) (f i) (g.get i).1
      (activeTicket k (patchCore (p.val+1) z y) B s.2 x))
  else 0

theorem nearFactor (p : Fin 44) (f : Fin g.length ↪ Fin n) :
    nearBill p B z s A x g f =
      mass (pinSets p.val z A g f) * residual p B z s A x g f := by
  unfold nearBill residual
  split
  · dsimp only
    simp_rw [normalize]
    rw [←avgTimes]
    rfl
  rw [mul_zero]

def markers (t lag : ℕ) (st : Fin n → Paired.Status) (g : List Tile)
    (f : Fin g.length ↪ Fin n) :=
  ∏ i, sliceFee t lag g.length (st (f i))

theorem pricedRoute (p : Fin 44) (f : Fin g.length ↪ Fin n)
    (packet : LivePacket k A (routeOf k z) p.val M st date inner)
    (lo : 27 ≤ p.val+1) (hi : p.val+1 ≤ 32) (hl : 4*B-(p.val+1) ≤ 3)
    (short : g.length ≤ 10) (legal : ∀ b, (g.get b).1+2 ≤ g.length)
    {R : ℚ} (nn : 0 ≤ R) (upper : residual p B z s A x g f ≤ R) :
    nearBill p B z s A x g f ≤
      ((∏ a, M a) / (Fintype.card (Fin n → Core k) : ℚ)) *
        (markers (p.val+1) (4*B-(p.val+1)) st g f * R) := by
  have m := markedMass packet z.1.isLt lo hi hl short legal f
  rw [nearFactor]
  refine (mul_le_mul_of_nonneg_left upper (by unfold mass;positivity)).trans
    ((mul_le_mul_of_nonneg_right m nn).trans_eq ?_)
  unfold markers
  ring
#print axioms pricedRoute
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
