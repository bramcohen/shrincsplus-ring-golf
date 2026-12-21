import Uniform2754OrderedPatchedChoice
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


def switched (p : Fin 44) (B : ℕ) (z : Core k) (s : Ranks (Fin n)) (x : Ticket)
    (U : Fin n → Finset (Core k)) (a : Fin n) (e : ℕ) :=
  avg (fun r =>
    ∑ d ∈ range (e+1), alternate p B U a e d
      (force p.val d (len e d) (Stopping.Patched.target p.val B z s.2 x r)) / 2^(len e d))

theorem alternative (p : Fin 44) (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (packet : LivePacket k A (routeOf k z) p.val M st date inner) (sub : ∀ a, T a ⊆ A a)
    (hi : p.val+1+(g.get i).1 < 44) (edge : (g.get i).2 = size (g.get i).1)
    (small : p.val < 4*B) (early : (g.get i).1 ≤ 8) (x : Ticket) :
    fixedSum p.val B z s (pinSets p.val z T g f) (uncharged S p.val m) /
      (Fintype.card (Fin n → Core k) : ℚ) ≤
      mass (pinSets p.val z A g f) *
        switched p B z s x (pinSets p.val z A g f) (f i) (g.get i).1 := by
  have inc (a : Fin n) : pinSets p.val z T g f a ⊆ pinSets p.val z A g f a :=
    filter_subset_filter _ (sub a)
  have req : ∀ (a : Bucket n) u, uncharged S p.val m k n a u → Event.regular k a u :=
    fun _ _ e => e.1.1.1.1
  refine (div_le_div_of_nonneg_right (fixedMono p.val B z s _ inc) (by positivity)).trans
    ((Continuing.cost p.val B _ req z _ s x).trans ?_)
  have eq := pricedMean p.val B (g.get i).1 s.2 z x
    (chosen p B (pinSets p.val z A g f) (f i) (g.get i).1) hi.le
  simp_rw [selected _ _ _ _ _ hi.le] at eq
  unfold switched
  rw [←eq,←avgTimes]
  apply avgMono
  intro y
  unfold chosen
  split
  · have stage := packet.stage (f i)
    have q := splitPin (z:=z) f i stage.closed (stage.ceiling.trans (Nat.le_add_right _ _))
      (activePrefix p.val p.isLt y B s.2 x) hi edge small early
    rw [normalize] at q
    exact q
  exact le_of_eq (originalPrice ..)
#print axioms alternative
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
