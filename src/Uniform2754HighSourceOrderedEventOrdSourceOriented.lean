import Uniform2754OrdinaryHistoryWindow
import Uniform2754ChainOrderedProofLateBits
import Uniform2754HighSourceOrderedEventOrdSourceSibling

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

def turnPerm (f : FrameOf) (n : ℕ) : Equiv.Perm (Bits n) where
  toFun b i := f.turnBit (b i)
  invFun b i := f.turnBit (b i)
  left_inv b := funext fun i => unturn f (b i)
  right_inv b := funext fun i => unturn f (b i)

def targetBits (k : Fin 3) (r : Ticket) (j n : ℕ) : Bits n :=
  turned (firstFrame k r j) (Event.path k r) (j+1) n

theorem replace_turn (k : Fin 3) (r : Ticket) {j n : ℕ} (hj : j < 46)
    (b : Bits n) :
    turnPerm (firstFrame k (Wide.replace r (j+1) b) j) n =
      turnPerm (firstFrame k r j) n := by
  apply Equiv.ext
  intro x
  funext i
  change (if !Event.turn (Wide.replace r (j+1) b) j then !(x i) else x i) =
    (if !Event.turn r j then !(x i) else x i)
  rw [Wide.outside r _ b _ hj (Or.inl (by omega))]

#print axioms replace_turn
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
