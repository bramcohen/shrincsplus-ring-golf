import Uniform2754HighSourceOrderedEventOrdGuardRanks
import Uniform2754HighSourceOrderedEventOrdGuardMean

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice

def digitsBackground (w : GuardWord) (s : Finset (Fin 3)) : ℚ :=
  singleMass 0 s (2/2048) + singleMass 1 s (2/2048) + singleMass 2 s (4/2048) +
  law (arriveDigits w) s / 2048 + (if s = ∅ then 2039/2048 else 0)

def wordPrice (w : GuardWord) (q c : ℕ) :=
  guardVal (law (compDigits w)) (digitsBackground w) q c

def lastPrice (q c : ℕ) := avg (fun r : Fin 255 => wordPrice (lastOf r) q c)

theorem mean_eq (k : Fin 3) (x : Ticket) (q c : ℕ) :
    meanGuard k x q c = lastPrice q c := by
  unfold meanGuard lastPrice
  apply congrArg avg
  funext r
  have hb : background k (xr x r) = digitsBackground (Event.last (xr x r)) := by
    funext s
    rw [background,arrive_rank]
    rfl
  have he : Event.last (xr x r) = lastOf r := by
    rw [Event.last,xr_last]
    rfl
  rw [fixed,comp_rank,hb,he,wordPrice]

#print axioms mean_eq
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
