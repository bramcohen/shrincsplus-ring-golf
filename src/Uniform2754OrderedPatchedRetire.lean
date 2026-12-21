import Uniform2754OrderedPatchedTarget
import Uniform2754ChainOrderedProofStopped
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


theorem forcePrefix (j B : ℕ) (s : Vector11) (z : Core k) (x r : Ticket)
    (d n : ℕ) (top : j+1+n ≤ 44) :
    Paired.Forest.Prefix (j+1) (routeOf k z)
      (Event.path k (force j d n (Stopping.Patched.target j B z s x r))) := by
  have reach : ∃ u, force j d n (Stopping.Patched.target j B z s x r) =
      Stopping.Patched.target j B z s x u := by
    induction n with
    | zero => exact ⟨r,rfl⟩
    | succ n ih =>
      obtain ⟨u,q⟩ := ih (by omega)
      rw [force,q,setAt,dif_pos (by omega)]
      split
      · exact ⟨u,rfl⟩
      exact ⟨Ordinary2754.Triple.Repair.Lag.toggle (j+1+n) (by omega) u,
        (Stopping.Patched.commute (u:=j+1+n) (j:=j) (by omega) (by omega) B s z x u).symm⟩
  obtain ⟨u,q⟩ := reach
  rw [q]
  exact activePrefix j (by omega) (draw k u).1 B s x

theorem retiredOwner (f : Fin g.length ↪ Fin n) (i : Fin g.length)
    (hi : j+1+(g.get i).1 ≤ 44) (edge : (g.get i).2 = size (g.get i).1)
    (short : (g.get i).1 ≤ 8) (lt : d < (g.get i).1) (B : ℕ) (s : Vector11) (x r : Ticket)
    (a : Ticket) (ha : a ∈ tickets (pinSets j z A g f) (f i)) :
    Retired k j d (force j d (len (g.get i).1 d) (Stopping.Patched.target j B z s x r)) a := by
  let e := (g.get i).1
  let u := Stopping.Patched.target j B z s x r
  let y := force j d (len e d) u
  have pre := forcePrefix j B s z x r d (len e d) (by unfold e len;omega)
  have pt : (firstFrame k y j).atSite e ((Event.path k a).site (j+1+e)) (↑(1024+2^e:ℕ)) := by
    push_cast
    exact startPin f i pre hi edge a ha
  intro b ne l low p child
  exact retiredTree (Ordinary2754.Triple.anchor k y j)
    (targetTurn j d (len e d) (by unfold len e;omega) (by unfold len e;omega) k u)
    pt short lt ne low child
#print axioms retiredOwner
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
