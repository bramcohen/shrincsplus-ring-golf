import Uniform2754IncompleteD1AnchorForward
import Uniform2754IncompleteD1Anchored
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Layout _root_.Uniform2754.D1.Fresh
open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily

structure ForwardBook (k : Fin 3) (j : Fin 44) where
  run : ∀ a ∈ 28::plan j k, AnchorForward ℕ rankPrice ⟨Event.width k,a,j.val⟩

namespace ForwardBook
variable {k : Fin 3} {j : Fin 44} (B : ForwardBook k j)

def price (z : ℕ × ℕ) (a : ℕ) :=
  if h : a ∈ 28::plan j k then (B.run a h).charge z else 0

theorem checked (z : ℕ × ℕ) (a : ℕ) (ha : a ∈ 28::plan j k) :
    anchorCost rankPrice ⟨Event.width k,a,j.val⟩ z ≤ B.price z a := by
  rw [price,dif_pos ha]
  exact (B.run a ha).bound z

def classBound (short : j.val ≤ 27) (z : ℕ × ℕ) :
    ClassEnvelope k j z (B.price z) :=
  anchoredClass k j short z _ (fun a ha _ => B.checked z a ha)

theorem groupBound (short : j.val ≤ 27) (q : ℕ) (hq : q ≤ 28)
    (z : ℕ × ℕ) (hz : z ∈ classes q) :
    groupMass k j q z ≤ selectedPrice (Event.width k) z.1 q (plan j k) (B.price z) :=
  (B.classBound short z).bound hq hz

#print axioms groupBound
end ForwardBook
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
